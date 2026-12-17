module

public import PathPrinting.NumericRoute
public import PathPrinting.ReversibleScan

@[expose] public section

namespace PathPrinting.Physical.Switch

abbrev Word (w : ℕ) := Fin w → Bool
abbrev Temp (w : ℕ) := Word (w + 1) × Bool

/-- Disjoint banks: read-only pick, dirty address, and temporary scan bits and flag. -/
abbrev Label (w : ℕ) := Word w × Word w × Temp w

def blank {w : ℕ} (pick a : Word w) (t : Bool := false) : Label w :=
  (pick, a, fun _ => false, t)

inductive Source
  | fixed
  | readPick

def Source.pattern {w : ℕ} : Source → Word w → Word w → Word w
  | .fixed, home, _ => home
  | .readPick, _, pick => pick

/-- Step gates touch two adjacent scan bits and an address bit, and
    additionally read the pick bit for `.readPick`. Copy touches the last
    scan bit and flag; flip touches the flag, one address bit and one pick bit.
    Any home bit used by a gate is a fixed circuit constant. -/
inductive Gate (w : ℕ)
  | step (src : Source) (i : Fin w)
  | copy
  | flip (i : Fin w)

def Gate.act {w : ℕ} (home : Word w) : Gate w → Label w → Label w
  | .step src i, (pick, a, s, t) =>
    (pick, a, Function.update s i.succ
      (s i.succ ^^ (s i.castSucc || (a i ^^ src.pattern home pick i))), t)
  | .copy, (pick, a, s, t) => (pick, a, s, t ^^ s (Fin.last w))
  | .flip i, (pick, a, s, t) =>
    (pick, Function.update a i (a i ^^ (t && (home i ^^ pick i))), s, t)

theorem Gate.act_involutive {w : ℕ} (home : Word w) (g : Gate w) :
    Function.Involutive (g.act home) := by
  rintro ⟨pick, a, s, t⟩
  cases g with
  | copy => simp [Gate.act]
  | step src i =>
    have h : i.castSucc ≠ i.succ := by
      intro e
      have := congrArg Fin.val e
      simp at this
    simp only [Gate.act, Function.update_self, Function.update_of_ne h]
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
    funext j
    by_cases hj : j = i.succ
    · subst j
      simp
    · simp [Function.update_of_ne hj]
  | flip i =>
    simp only [Gate.act, Function.update_self]
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    funext j
    by_cases hj : j = i
    · subst j
      simp
    · simp [Function.update_of_ne hj]

abbrev Code (w : ℕ) := List (Gate w)

def Code.run {w : ℕ} (p : Code w) (home : Word w) (x : Label w) : Label w :=
  p.foldl (fun x g => g.act home x) x

theorem Code.run_append {w : ℕ} (p q : Code w) (home : Word w) (x : Label w) :
    (p ++ q).run home x = q.run home (p.run home x) := by
  simp [Code.run, List.foldl_append]

theorem Code.reverse_run {w : ℕ} (p : Code w) (home : Word w) (x : Label w) :
    Code.run p.reverse home (p.run home x) = x := by
  induction p generalizing x with
  | nil => rfl
  | cons g p ih =>
    rw [List.reverse_cons]
    change Code.run (p.reverse ++ [g]) home (Code.run p home (g.act home x)) = x
    rw [Code.run_append, ih]
    exact g.act_involutive home x

/-- The same gate list reversed is an inverse on the entire label space. -/
def Code.perm {w : ℕ} (p : Code w) (home : Word w) : Equiv.Perm (Label w) where
  toFun := p.run home
  invFun := Code.run p.reverse home
  left_inv := p.reverse_run home
  right_inv x := by simpa using Code.reverse_run p.reverse home x

def prefixGates {w : ℕ} (g : Fin w → Gate w) : (k : ℕ) → k ≤ w → Code w
  | 0, _ => []
  | k + 1, h => prefixGates g k (Nat.le_of_succ_le h) ++ [g ⟨k, h⟩]

private theorem prefix_length {w : ℕ} (g : Fin w → Gate w) (k : ℕ) (h : k ≤ w) :
    (prefixGates g k h).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [prefixGates, List.length_append, ih]; rfl

def mismatchAt {w : ℕ} (a p : Word w) : ℕ → Bool
  | 0 => false
  | k + 1 => mismatchAt a p k || (if h : k < w then a ⟨k, h⟩ ^^ p ⟨k, h⟩ else false)

private theorem mismatchAt_false_iff {w : ℕ} (a p : Word w) (k : ℕ) (h : k ≤ w) :
    mismatchAt a p k = false ↔ ∀ i : Fin w, i.val < k → a i = p i := by
  induction k with
  | zero => simp [mismatchAt]
  | succ k ih =>
    have hk : k < w := h
    have hx : (a ⟨k, hk⟩ ^^ p ⟨k, hk⟩) = false ↔ a ⟨k, hk⟩ = p ⟨k, hk⟩ := by
      cases a ⟨k, hk⟩ <;> cases p ⟨k, hk⟩ <;> decide
    rw [mismatchAt, dite_eq_left hk, Bool.or_eq_false_iff, ih (Nat.le_of_lt hk), hx]
    constructor
    · rintro ⟨h₁, h₂⟩ i hi
      by_cases hil : i.val < k
      · exact h₁ i hil
      · have : i = ⟨k, hk⟩ := Fin.ext (by change i.val = k; omega)
        simpa [this] using h₂
    · exact fun h => ⟨fun i hi => h i (by omega), h ⟨k, hk⟩ (Nat.lt_succ_self k)⟩

def mismatch {w : ℕ} (a p : Word w) : Bool := mismatchAt a p w

theorem mismatch_eq_decide {w : ℕ} (a p : Word w) : mismatch a p = decide (a ≠ p) := by
  have h : mismatch a p = false ↔ a = p := by
    rw [mismatch, mismatchAt_false_iff a p w le_rfl]
    exact ⟨fun h => funext (fun i => h i i.isLt), fun h i _ => congrFun h i⟩
  by_cases e : a = p
  · rw [h.mpr e]
    simp [e]
  · cases hm : mismatch a p with
    | false => exact (e (h.mp hm)).elim
    | true => simp [e]

private theorem prefix_step_run {w : ℕ} (src : Source) (home pick a : Word w)
    (t : Bool) (k : ℕ) (h : k ≤ w) :
    (prefixGates (Gate.step src) k h).run home (blank pick a t) =
      (pick, a, fun j => if j.val ≤ k then mismatchAt a (src.pattern home pick) j.val
                         else false, t) := by
  induction k with
  | zero =>
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
    funext j
    change false = if j.val ≤ 0 then mismatchAt a (src.pattern home pick) j.val else false
    by_cases hj : j.val = 0 <;> simp [hj, mismatchAt]
  | succ k ih =>
    rw [prefixGates, Code.run_append, ih]
    let i : Fin w := ⟨k, h⟩
    simp only [Code.run, List.foldl_cons, List.foldl_nil, Gate.act]
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
    funext j
    by_cases hj : j = i.succ
    · subst j
      simp [i, mismatchAt, show ¬ k + 1 ≤ k by omega, show k < w from h]
    · have hne : j.val ≠ k + 1 := fun e => hj (Fin.ext e)
      dsimp only
      rw [Function.update_of_ne hj]
      split_ifs <;> first | rfl | omega

def steps (w : ℕ) (src : Source) : Code w :=
  prefixGates (Gate.step src) w le_rfl

def scan (w : ℕ) (src : Source) : Code w :=
  steps w src ++ [Gate.copy] ++ (steps w src).reverse

theorem scan_length (w : ℕ) (src : Source) : (scan w src).length = 2 * w + 1 := by
  simp [scan, steps, prefix_length]
  omega

theorem scan_reverse (w : ℕ) (src : Source) : (scan w src).reverse = scan w src := by
  simp [scan, List.reverse_append, List.append_assoc]

private theorem steps_run {w : ℕ} (src : Source) (home pick a : Word w) (t : Bool) :
    (steps w src).run home (blank pick a t) =
      (pick, a, fun j => mismatchAt a (src.pattern home pick) j.val, t) := by
  rw [steps, prefix_step_run]
  simp [show ∀ j : Fin (w + 1), j.val ≤ w from fun j => Nat.le_of_lt_succ j.isLt]

theorem scan_run {w : ℕ} (src : Source) (home pick a : Word w) (t : Bool) :
    (scan w src).run home (blank pick a t) =
      blank pick a (t ^^ mismatch a (src.pattern home pick)) := by
  rw [scan, Code.run_append, Code.run_append, steps_run]
  have h := (steps w src).reverse_run home
    (blank pick a (t ^^ mismatch a (src.pattern home pick)))
  rw [steps_run] at h
  simpa [Code.run, Gate.act, mismatch] using h

def flipped {w : ℕ} (home pick a : Word w) (t : Bool) : Word w :=
  fun i => a i ^^ (t && (home i ^^ pick i))

def flips (w : ℕ) : Code w := prefixGates Gate.flip w le_rfl

private theorem prefix_flip_run {w : ℕ} (home pick a : Word w) (s : Word (w + 1))
    (t : Bool) (k : ℕ) (h : k ≤ w) :
    (prefixGates Gate.flip k h).run home (pick, a, s, t) =
      (pick, fun j => if j.val < k then flipped home pick a t j else a j, s, t) := by
  induction k with
  | zero => simp [prefixGates, Code.run]
  | succ k ih =>
    rw [prefixGates, Code.run_append, ih]
    let i : Fin w := ⟨k, h⟩
    simp only [Code.run, List.foldl_cons, List.foldl_nil, Gate.act]
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    funext j
    by_cases hj : j = i
    · subst j
      simp [i, flipped]
    · have hne : j.val ≠ k := fun e => hj (Fin.ext e)
      dsimp only
      rw [Function.update_of_ne hj]
      split_ifs <;> first | rfl | omega

theorem flips_run {w : ℕ} (home pick a : Word w) (s : Word (w + 1)) (t : Bool) :
    (flips w).run home (pick, a, s, t) = (pick, flipped home pick a t, s, t) := by
  rw [flips, prefix_flip_run]
  simp [show ∀ j : Fin w, j.val < w from Fin.isLt]

theorem flips_involutive {w : ℕ} (home : Word w) :
    Function.Involutive ((flips w).run home) := by
  rintro ⟨pick, a, s, t⟩
  rw [flips_run, flips_run]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  funext i
  simp [flipped]

def active {w : ℕ} (home pick a : Word w) : Bool :=
  mismatch a home ^^ mismatch a pick

theorem flipped_active_eq_swap {w : ℕ} (home pick a : Word w) :
    flipped home pick a (active home pick a) = Equiv.swap home pick a := by
  by_cases h : a = home
  · subst a
    rw [Equiv.swap_apply_left]
    by_cases hp : home = pick
    · subst pick
      funext i
      simp [flipped]
    · funext i
      simp [flipped, active, mismatch_eq_decide, hp]
  · by_cases hp : a = pick
    · subst a
      rw [Equiv.swap_apply_right]
      funext i
      rw [flipped, active, mismatch_eq_decide, mismatch_eq_decide]
      simp [h, Bool.xor_left_comm]
    · rw [Equiv.swap_apply_of_ne_of_ne h hp]
      funext i
      simp [flipped, active, mismatch_eq_decide, h, hp]

theorem active_swap {w : ℕ} (home pick a : Word w) :
    active home pick (Equiv.swap home pick a) = active home pick a := by
  by_cases h : a = home
  · subst a
    rw [Equiv.swap_apply_left]
    by_cases hp : home = pick
    · simp [hp]
    · simp [active, mismatch_eq_decide, hp, Ne.symm hp]
  · by_cases hp : a = pick
    · subst a
      rw [Equiv.swap_apply_right]
      simp [active, mismatch_eq_decide, h, Ne.symm h]
    · rw [Equiv.swap_apply_of_ne_of_ne h hp]

def tests (w : ℕ) : Code w := scan w .fixed ++ scan w .readPick

/-- Compute the equality-parity flag, flip the address, then uncompute the
    flag by running the same two scans in reverse order. -/
def program (w : ℕ) : Code w := tests w ++ flips w ++ (tests w).reverse

theorem program_length (w : ℕ) : (program w).length = 9 * w + 4 := by
  simp [program, tests, scan_length, flips, prefix_length]
  omega

/-- Full-space involution, even when the temporary bits are dirty. -/
theorem program_involutive {w : ℕ} (home : Word w) :
    Function.Involutive ((program w).run home) := by
  intro x
  simp only [program, Code.run_append]
  have hr := Code.reverse_run (tests w).reverse home
  rw [List.reverse_reverse] at hr
  rw [hr, flips_involutive home, Code.reverse_run]

/-- The address swap with a preserved coherent pick word and clean temporaries. -/
theorem program_run {w : ℕ} (home pick a : Word w) :
    (program w).run home (blank pick a) = blank pick (Equiv.swap home pick a) := by
  simp only [program, tests, List.reverse_append, scan_reverse, Code.run_append,
    scan_run, Source.pattern, Bool.false_xor]
  rw [show (mismatch a home ^^ mismatch a pick) = active home pick a by rfl]
  rw [show blank pick a (active home pick a) =
    (pick, a, fun _ => false, active home pick a) by rfl]
  rw [flips_run, flipped_active_eq_swap]
  change (scan w .fixed).run home
    ((scan w .readPick).run home (blank pick (Equiv.swap home pick a) (active home pick a))) = _
  simp only [scan_run, Source.pattern]
  rw [← active_swap home pick a]
  simp [active]

theorem card_temp (w : ℕ) : Fintype.card (Temp w) = 2 ^ (w + 2) := by
  simp only [Temp, Fintype.card_prod, Word, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  change 2 ^ (w + 1) * 2 ^ 1 = 2 ^ (w + 2)
  rw [← pow_add]

theorem card_label (w : ℕ) : Fintype.card (Label w) = 2 ^ (3 * w + 2) := by
  change Fintype.card (Word w × Word w × Temp w) = _
  rw [Fintype.card_prod, Fintype.card_prod, card_temp]
  simp only [Word, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, ← pow_add]
  congr 1
  omega

end PathPrinting.Physical.Switch
