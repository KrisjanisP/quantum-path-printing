module

public import PathPrinting.ArborSwitch
public import PathPrinting.IndexAdapters
public import PathPrinting.ReversibleOrder

@[expose] public section

namespace PathPrinting.Physical.Selector

/-- Candidate, enable flag, fallback head, and suffix. All are read-only. -/
abbrev Input (u p : ℕ) := Fin (2 ^ u) × Bool × Word u × Word p

def pick {u p : ℕ} (n : ℕ) (x : Input u p) : Word (u + p) :=
  SeedWalk.joinDigits u p
    (if x.2.1 && decide (x.1.val < n) then digits u x.1 else x.2.2.1, x.2.2.2)

/-- The first bank is the comparator scratch and predicate. The switch
    bank contains the temporary pick, dirty address, and switch scratch. -/
abbrev Label (u p : ℕ) := Switch.Temp u × Switch.Label (u + p)

def blank {u p : ℕ} (a : Word (u + p)) : Label u p :=
  ((fun _ => false, false), Switch.blank (fun _ => false) a)

/-- The coordinate is fixed by the gate. A head bit reads enable, predicate,
    candidate bit and fallback bit; a suffix bit reads just its suffix bit. -/
def selectBit {u p : ℕ} (x : Input u p) (t : Bool) (i : Fin (u + p)) : Bool :=
  Fin.append (fun j => if x.2.1 && t then x.1.val.testBit j.val else x.2.2.1 j)
    x.2.2.2 i

theorem selectBit_eq_pick {u p : ℕ} (n : ℕ) (x : Input u p) :
    selectBit x (decide (x.1.val < n)) = pick n x := by
  funext i
  by_cases h : (x.2.1 && decide (x.1.val < n)) = true
  · simp [selectBit, pick, SeedWalk.joinDigits, h]
    rfl
  · simp [selectBit, pick, SeedWalk.joinDigits, h]

inductive Gate (u p : ℕ)
  | compare (g : Ripple.Gate u)
  | toggle
  | select (i : Fin (u + p))
  | switch (g : Switch.Gate (u + p))

def Gate.act {u p : ℕ} (home : Word (u + p)) (x : Input u p) :
    Gate u p → Label u p → Label u p
  | .compare g, (c, l) => ((g.act (x.1, c)).2, l)
  | .toggle, ((s, t), l) => ((s, !t), l)
  | .select i, (c, q, a, s) =>
    (c, Function.update q i (q i ^^ selectBit x c.2 i), a, s)
  | .switch g, (c, l) => (c, g.act home l)

private theorem compare_preserves_candidate {u : ℕ} (g : Ripple.Gate u)
    (j : Fin (2 ^ u)) (c : Switch.Temp u) : (g.act (j, c)).1 = j := by
  cases g <;> rfl

private theorem compare_rebuild {u : ℕ} (g : Ripple.Gate u)
    (j : Fin (2 ^ u)) (c : Switch.Temp u) : (j, (g.act (j, c)).2) = g.act (j, c) :=
  Prod.ext (compare_preserves_candidate g j c).symm rfl

theorem Gate.act_involutive {u p : ℕ} (home : Word (u + p)) (x : Input u p)
    (g : Gate u p) : Function.Involutive (g.act home x) := by
  rintro ⟨c, q, a, s⟩
  cases g with
  | compare g =>
    simp only [Gate.act, compare_rebuild, Ripple.Gate.act_involutive]
  | toggle => simp [Gate.act]
  | select i =>
    simp only [Gate.act, Function.update_self]
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    funext j
    by_cases hj : j = i
    · subst j
      simp
    · simp [Function.update_of_ne hj]
  | switch g =>
    simp only [Gate.act]
    rw [Switch.Gate.act_involutive home g (q, a, s)]

abbrev Code (u p : ℕ) := List (Gate u p)

def Code.run {u p : ℕ} (gs : Code u p) (home : Word (u + p)) (x : Input u p)
    (l : Label u p) : Label u p :=
  gs.foldl (fun l g => g.act home x l) l

theorem Code.run_append {u p : ℕ} (gs hs : Code u p) (home : Word (u + p))
    (x : Input u p) (l : Label u p) :
    (gs ++ hs).run home x l = hs.run home x (gs.run home x l) := by
  simp [Code.run, List.foldl_append]

theorem Code.reverse_run {u p : ℕ} (gs : Code u p) (home : Word (u + p))
    (x : Input u p) (l : Label u p) :
    Code.run gs.reverse home x (gs.run home x l) = l := by
  induction gs generalizing l with
  | nil => rfl
  | cons g gs ih =>
    rw [List.reverse_cons]
    change Code.run (gs.reverse ++ [g]) home x (Code.run gs home x (g.act home x l)) = l
    rw [Code.run_append, ih]
    exact g.act_involutive home x l

/-- For each read-only input this is a permutation of the whole label space. -/
def Code.perm {u p : ℕ} (gs : Code u p) (home : Word (u + p)) (x : Input u p) :
    Equiv.Perm (Label u p) where
  toFun := gs.run home x
  invFun := Code.run gs.reverse home x
  left_inv := gs.reverse_run home x
  right_inv l := by simpa using Code.reverse_run gs.reverse home x l

private theorem compare_map_run {u p : ℕ} (gs : Ripple.Code u)
    (home : Word (u + p)) (x : Input u p) (c : Switch.Temp u)
    (l : Switch.Label (u + p)) :
    Code.run (gs.map Gate.compare) home x (c, l) = ((gs.run (x.1, c)).2, l) := by
  induction gs generalizing c with
  | nil => rfl
  | cons g gs ih =>
    change Code.run (gs.map Gate.compare) home x ((g.act (x.1, c)).2, l) =
      ((Ripple.Code.run gs (g.act (x.1, c))).2, l)
    rw [ih, compare_rebuild]

def compare (u p n : ℕ) : Code u p :=
  if n < 2 ^ u then (Ripple.program u (Ripple.borrow n)).map Gate.compare else [.toggle]

theorem compare_length_le (u p n : ℕ) : (compare u p n).length ≤ 2 * u + 1 := by
  by_cases h : n < 2 ^ u <;> simp [compare, h, Ripple.program_length]

theorem compare_run {u p n : ℕ} (hn : n ≤ 2 ^ u) (home : Word (u + p))
    (x : Input u p) (l : Switch.Label (u + p)) :
    (compare u p n).run home x ((fun _ => false, false), l) =
      ((fun _ => false, decide (x.1.val < n)), l) := by
  by_cases h : n < 2 ^ u
  · rw [compare, ite_eq_left h, compare_map_run]
    change (((Ripple.program u (Ripple.borrow n)).run (Ripple.blank x.1 false)).2, l) = _
    rw [Ripple.compare_run h]
    simp [Ripple.blank]
  · have he : n = 2 ^ u := le_antisymm hn (Nat.le_of_not_gt h)
    have hx : x.1.val < n := he.symm ▸ x.1.isLt
    simp [compare, h, Code.run, Gate.act, hx]

def select (u p : ℕ) : Code u p := (List.finRange (u + p)).map Gate.select

theorem select_length (u p : ℕ) : (select u p).length = u + p := by
  simp [select]

private theorem select_map_run {u p : ℕ} (is : List (Fin (u + p))) (hi : is.Nodup)
    (home : Word (u + p)) (x : Input u p) (c : Switch.Temp u)
    (q a : Word (u + p)) (s : Switch.Temp (u + p)) :
    Code.run (is.map Gate.select) home x (c, q, a, s) =
      (c, fun j => q j ^^ (if j ∈ is then selectBit x c.2 j else false), a, s) := by
  induction is generalizing q with
  | nil => simp [Code.run]
  | cons i is ih =>
    have hn := List.nodup_cons.mp hi
    change Code.run (is.map Gate.select) home x
      (c, Function.update q i (q i ^^ selectBit x c.2 i), a, s) = _
    rw [ih hn.2]
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    funext j
    by_cases hj : j = i
    · subst j
      simp [hn.1]
    · simp [hj]

theorem select_run {u p : ℕ} (home : Word (u + p)) (x : Input u p)
    (c : Switch.Temp u) (q a : Word (u + p)) (s : Switch.Temp (u + p)) :
    (select u p).run home x (c, q, a, s) =
      (c, fun j => q j ^^ selectBit x c.2 j, a, s) := by
  rw [select, select_map_run _ (List.nodup_finRange _)]
  simp [List.mem_finRange]

private theorem switch_map_run {u p : ℕ} (gs : Switch.Code (u + p))
    (home : Word (u + p)) (x : Input u p) (c : Switch.Temp u) (l : Switch.Label (u + p)) :
    Code.run (gs.map Gate.switch) home x (c, l) = (c, gs.run home l) := by
  induction gs generalizing l with
  | nil => rfl
  | cons g gs ih =>
    change Code.run (gs.map Gate.switch) home x (c, g.act home l) =
      (c, Switch.Code.run gs home (g.act home l))
    exact ih _

def prepare (u p n : ℕ) : Code u p := compare u p n ++ select u p

theorem prepare_run {u p n : ℕ} (hn : n ≤ 2 ^ u) (home : Word (u + p))
    (x : Input u p) (a : Word (u + p)) :
    (prepare u p n).run home x (blank a) =
      ((fun _ => false, decide (x.1.val < n)), Switch.blank (pick n x) a) := by
  rw [prepare, Code.run_append, blank, compare_run hn]
  change (select u p).run home x
    ((fun _ => false, decide (x.1.val < n)), fun _ => false, a, fun _ => false, false) = _
  rw [select_run]
  simp [selectBit_eq_pick n x, Switch.blank]

def program (u p n : ℕ) : Code u p :=
  prepare u p n ++ (Switch.program (u + p)).map Gate.switch ++ (prepare u p n).reverse

theorem program_length (u p n : ℕ) :
    (program u p n).length ≤ 4 * u + 11 * (u + p) + 6 := by
  have h := compare_length_le u p n
  simp only [program, prepare, List.length_append, List.length_reverse, List.length_map,
    Switch.program_length, select_length]
  omega

theorem program_involutive {u p : ℕ} (n : ℕ) (home : Word (u + p)) (x : Input u p) :
    Function.Involutive ((program u p n).run home x) := by
  have hm : Function.Involutive
      (Code.run ((Switch.program (u + p)).map Gate.switch) home x) := by
    rintro ⟨c, z⟩
    rw [switch_map_run, switch_map_run, Switch.program_involutive home z]
  intro l
  simp only [program, Code.run_append]
  have hr := Code.reverse_run (prepare u p n).reverse home x
  rw [List.reverse_reverse] at hr
  rw [hr, hm, Code.reverse_run]

/-- The computed pick is uncomputed along with both sets of scan bits and flags. -/
theorem program_run {u p n : ℕ} (hn : n ≤ 2 ^ u) (home : Word (u + p))
    (x : Input u p) (a : Word (u + p)) :
    (program u p n).run home x (blank a) = blank (Equiv.swap home (pick n x) a) := by
  simp only [program, Code.run_append, prepare_run hn, switch_map_run, Switch.program_run]
  have hr := Code.reverse_run (prepare u p n) home x (blank (Equiv.swap home (pick n x) a))
  rw [prepare_run hn] at hr
  exact hr

theorem card_label (u p : ℕ) : Fintype.card (Label u p) = 2 ^ (u + 3 * (u + p) + 4) := by
  change Fintype.card (Switch.Temp u × Switch.Label (u + p)) = _
  rw [Fintype.card_prod, Switch.card_temp, Switch.card_label, ← pow_add]
  congr 1
  omega

theorem card_input (u p : ℕ) : Fintype.card (Input u p) = 2 ^ (2 * u + p + 1) := by
  simp only [Input, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Word, Fintype.card_fun]
  change 2 ^ u * (2 ^ 1 * (2 ^ u * 2 ^ p)) = _
  simp only [← pow_add]
  congr 1
  omega

end PathPrinting.Physical.Selector
