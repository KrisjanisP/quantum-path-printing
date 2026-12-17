module

public import PathPrinting.IndexAdapters

@[expose] public section
namespace PathPrinting.Physical.Priority

abbrev Mask (p : ℕ) := Word (2^p)
abbrev Target (p : ℕ) := Word (1+p)
abbrev Carry (p : ℕ) := Word (2^p+1)

/-- Read-only mask, dirty target, and carry wires, in that order. -/
abbrev Label (p : ℕ) := Mask p × Target p × Carry p

def blank {p : ℕ} (mask : Mask p) (t : Target p) : Label p :=
  (mask, t, zero (2^p+1))

/-- Both gates touch at most three wires. The output bit `bit` of an
emission gate is a literal of the gate list, not a wire. -/
inductive Gate (p : ℕ)
  | step (i : Fin (2^p))
  | emit (i : Fin (2^p)) (j : Fin (1+p)) (bit : Bool)

def Gate.act {p : ℕ} : Gate p → Label p → Label p
  | .step i, (mask,t,s) =>
    (mask,t,Function.update s i.succ (s i.succ ^^ (s i.castSucc || mask i)))
  | .emit i j bit, (mask,t,s) =>
    (mask,Function.update t j (t j ^^ ((!s i.castSucc && mask i) && bit)),s)

private theorem update_xor_twice {n : ℕ} (w : Word n) (j : Fin n) (b : Bool) :
    Function.update (Function.update w j (w j ^^ b)) j ((w j ^^ b) ^^ b) = w := by
  simp

theorem Gate.act_involutive {p : ℕ} (g : Gate p) : Function.Involutive g.act := by
  rintro ⟨mask,t,s⟩
  cases g with
  | step i =>
    have h : i.castSucc ≠ i.succ := by
      intro e
      simpa using congrArg Fin.val e
    simp only [Gate.act, Function.update_self, Function.update_of_ne h, update_xor_twice]
  | emit i j bit =>
    simp only [Gate.act, Function.update_self, update_xor_twice]

abbrev Code (p : ℕ) := List (Gate p)

def Code.run {p : ℕ} (c : Code p) (x : Label p) : Label p :=
  c.foldl (fun x g => g.act x) x

theorem Code.run_cons {p : ℕ} (g : Gate p) (c : Code p) (x : Label p) :
    Code.run (g :: c) x = c.run (g.act x) := rfl

theorem Code.run_append {p : ℕ} (c d : Code p) (x : Label p) :
    Code.run (c ++ d) x = d.run (c.run x) := List.foldl_append

theorem Code.run_mask {p : ℕ} (c : Code p) (x : Label p) : (c.run x).1 = x.1 := by
  induction c generalizing x with
  | nil => rfl
  | cons g c ih =>
    rw [Code.run_cons, ih]
    rcases x with ⟨mask,t,s⟩
    cases g <;> rfl

theorem Code.reverse_run {p : ℕ} (c : Code p) (x : Label p) :
    Code.run c.reverse (c.run x) = x := by
  induction c generalizing x with
  | nil => rfl
  | cons g c ih =>
    rw [List.reverse_cons, Code.run_append]
    change g.act (Code.run c.reverse (Code.run c (g.act x))) = x
    rw [ih]
    exact g.act_involutive x

/-- The inverse on the entire label space, including dirty carries, is the reversed list. -/
def Code.perm {p : ℕ} (c : Code p) : Equiv.Perm (Label p) where
  toFun := c.run
  invFun := Code.run c.reverse
  left_inv := c.reverse_run
  right_inv x := by simpa using Code.reverse_run c.reverse x

def prefixCode {p : ℕ} (block : Fin (2^p) → Code p) : (k : ℕ) → k ≤ 2^p → Code p
  | 0, _ => []
  | k+1, h => prefixCode block k (Nat.le_of_succ_le h) ++ block ⟨k,h⟩

private theorem prefix_length {p d : ℕ} (block : Fin (2^p) → Code p)
    (hlen : ∀ i, (block i).length = d) (k : ℕ) (h : k ≤ 2^p) :
    (prefixCode block k h).length = k*d := by
  induction k with
  | zero => simp [prefixCode]
  | succ k ih => rw [prefixCode, List.length_append, ih, hlen, Nat.succ_mul]

def hitPrefix {p : ℕ} (mask : Mask p) (k : ℕ) : Option (Fin (2^p)) :=
  ((List.finRange (2^p)).take k).find? mask

private theorem hitPrefix_succ {p : ℕ} (mask : Mask p) (k : ℕ) (h : k < 2^p) :
    hitPrefix mask (k+1) =
      (hitPrefix mask k).or (if mask ⟨k,h⟩ then some ⟨k,h⟩ else none) := by
  have hl : k < (List.finRange (2^p)).length := by simpa using h
  simp only [hitPrefix, List.take_succ_eq_append_getElem hl, List.find?_append,
    List.getElem_finRange, List.find?_singleton]
  rfl

/-- The emitted word contains the earliest set slot, or all zeros if there is none. -/
def answer {p : ℕ} (mask : Mask p) : Target p :=
  flagged (digits p) ((List.finRange (2^p)).find? (fun i => mask i))

private theorem flagged_none (p : ℕ) (j : Fin (1+p)) :
    flagged (digits p) none j = false := by
  refine Fin.addCases ?_ ?_ j <;> intro k <;> simp [flagged]

private def seen {p : ℕ} (mask : Mask p) : Carry p :=
  fun r => (hitPrefix mask r.val).isSome

private theorem seen_step {p : ℕ} (mask : Mask p) (i : Fin (2^p)) :
    seen mask i.succ = (seen mask i.castSucc || mask i) := by
  change (hitPrefix mask (i.val+1)).isSome = ((hitPrefix mask i.val).isSome || mask i)
  rw [hitPrefix_succ mask i.val i.isLt]
  cases hitPrefix mask i.val <;> cases mask i <;> rfl

private def partialSeen {p : ℕ} (mask : Mask p) (k : ℕ) : Carry p :=
  fun r => if r.val ≤ k then seen mask r else false

private theorem scan_prefix_run {p : ℕ} (mask : Mask p) (t : Target p)
    (k : ℕ) (h : k ≤ 2^p) :
    (prefixCode (fun i => [.step i]) k h).run (blank mask t) = (mask,t,partialSeen mask k) := by
  induction k with
  | zero =>
    refine Prod.ext rfl (Prod.ext rfl ?_)
    funext j
    by_cases hj : j.val = 0 <;>
      simp [prefixCode, Code.run, blank, zero, partialSeen, seen, hitPrefix, hj]
  | succ k ih =>
    rw [prefixCode, Code.run_append, ih]
    let i : Fin (2^p) := ⟨k,h⟩
    change (Gate.step i).act (mask,t,partialSeen mask k) = (mask,t,partialSeen mask (k+1))
    refine Prod.ext rfl (Prod.ext rfl ?_)
    funext j
    change Function.update (partialSeen mask k) i.succ
      (partialSeen mask k i.succ ^^ (partialSeen mask k i.castSucc || mask i)) j = _
    by_cases hj : j = i.succ
    · subst j
      simpa only [Function.update_self, partialSeen, Fin.val_succ, Fin.val_castSucc,
        show i.val = k by rfl, ite_eq_right (show ¬k+1 ≤ k by omega), ite_eq_left le_rfl,
        Bool.false_xor] using (seen_step mask i).symm
    · have hne : j.val ≠ k+1 := fun e => hj (Fin.ext e)
      rw [Function.update_of_ne hj]
      simp only [partialSeen]
      split_ifs <;> first | rfl | omega

def scan (p : ℕ) : Code p :=
  prefixCode (fun i => [.step i]) (2^p) le_rfl

private theorem scan_run {p : ℕ} (mask : Mask p) (t : Target p) :
    (scan p).run (blank mask t) = (mask,t,seen mask) := by
  rw [scan, scan_prefix_run]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext j
  simp [partialSeen, Nat.le_of_lt_succ j.isLt]

def emits {p : ℕ} (i : Fin (2^p)) : Code p :=
  (List.finRange (1+p)).map (fun j => .emit i j (flagged (digits p) (some i) j))

private theorem emitList_run {p : ℕ} (i : Fin (2^p)) (js : List (Fin (1+p)))
    (hn : js.Nodup) (mask : Mask p) (t : Target p) (s : Carry p) :
    Code.run (js.map (fun j => .emit i j (flagged (digits p) (some i) j))) (mask,t,s) =
      (mask,(fun j => if j ∈ js then
        t j ^^ ((!s i.castSucc && mask i) && flagged (digits p) (some i) j) else t j),s) := by
  induction js generalizing t with
  | nil => simp [Code.run]
  | cons a js ih =>
    obtain ⟨ha, hn⟩ := List.nodup_cons.mp hn
    rw [List.map_cons, Code.run_cons]
    simp only [Gate.act]
    rw [ih hn]
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    funext j
    by_cases hj : j = a
    · subst j
      simp [ha]
    · simp [hj]

private theorem emits_run {p : ℕ} (i : Fin (2^p)) (mask : Mask p)
    (t : Target p) (s : Carry p) :
    (emits i).run (mask,t,s) =
      (mask,(fun j => t j ^^ ((!s i.castSucc && mask i) && flagged (digits p) (some i) j)),s) := by
  rw [emits, emitList_run i _ (List.nodup_finRange _)]
  simp [List.mem_finRange]

private theorem emit_prefix_run {p : ℕ} (mask : Mask p) (t : Target p)
    (k : ℕ) (h : k ≤ 2^p) :
    (prefixCode emits k h).run (mask,t,seen mask) =
      (mask,xorWord t (flagged (digits p) (hitPrefix mask k)),seen mask) := by
  induction k with
  | zero =>
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    funext j
    simp [prefixCode, Code.run, xorWord, hitPrefix, flagged_none]
  | succ k ih =>
    rw [prefixCode, Code.run_append, ih, emits_run]
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    funext j
    let i : Fin (2^p) := ⟨k,h⟩
    change ((t j ^^ flagged (digits p) (hitPrefix mask k) j) ^^
      ((!(hitPrefix mask k).isSome && mask i) && flagged (digits p) (some i) j)) =
        (t j ^^ flagged (digits p) (hitPrefix mask (k+1)) j)
    have hr := hitPrefix_succ mask k h
    change hitPrefix mask (k+1) =
      (hitPrefix mask k).or (if mask i then some i else none) at hr
    rw [hr]
    cases hitPrefix mask k <;> cases mask i <;> simp [flagged_none]

def program (p : ℕ) : Code p :=
  scan p ++ prefixCode emits (2^p) le_rfl ++ (scan p).reverse

theorem program_run {p : ℕ} (mask : Mask p) (t : Target p) :
    (program p).run (blank mask t) = blank mask (xorWord t (answer mask)) := by
  rw [program, Code.run_append, Code.run_append, scan_run, emit_prefix_run]
  have he := (scan p).reverse_run (blank mask (xorWord t (answer mask)))
  rw [scan_run] at he
  have htake := List.take_of_length_le
    (l := List.finRange (2^p)) (i := 2^p) (by simp)
  simpa [answer, hitPrefix, htake] using he

theorem program_perm {p : ℕ} (mask : Mask p) (t : Target p) :
    (program p).perm (blank mask t) = blank mask (xorWord t (answer mask)) :=
  program_run mask t

/-- Embed a logical mask and target with a clean carry bank. -/
def cleanLabel (p : ℕ) : Mask p × Target p ↪ Label p where
  toFun x := blank x.1 x.2
  inj' := by
    intro x y h
    exact Prod.ext (congrArg (fun z : Label p => z.1) h) (congrArg (fun z : Label p => z.2.1) h)

/-- The ideal query has separate widths for the mask and the target. -/
def ideal (p : ℕ) : Equiv.Perm (Mask p × Target p) :=
  let action := fun x : Mask p × Target p => (x.1, xorWord x.2 (answer x.1))
  have undo : Function.Involutive action := fun x => Prod.ext rfl (by
    funext j
    change ((x.2 j ^^ answer x.1 j) ^^ answer x.1 j) = x.2 j
    simp)
  ⟨action, action, undo, undo⟩

theorem program_clean {p : ℕ} (x : Mask p × Target p) :
    (program p).perm (cleanLabel p x) = cleanLabel p (ideal p x) :=
  program_perm x.1 x.2

/-- The circuit agrees with the ideal XOR query on arbitrary amplitude families. -/
theorem program_wave {p : ℕ} {A : Type} [Zero A] (v : Mask p × Target p → A) :
    Ripple.permute (program p).perm (Ripple.inject (cleanLabel p) v) =
      Ripple.inject (cleanLabel p) (Ripple.permute (ideal p) v) :=
  Ripple.permute_inject _ _ _ program_clean v

theorem program_length (p : ℕ) : (program p).length = 2^p*(p+3) := by
  have hs : (scan p).length = 2^p := by
    simp [scan, prefix_length (fun i => [.step i]) (d := 1) (fun _ => rfl)]
  have he : ∀ i : Fin (2^p), (emits i).length = 1+p := fun _ => by simp [emits]
  simp only [program, List.length_append, List.length_reverse, hs, prefix_length emits he]
  rw [show p+3 = 1+(1+p)+1 by omega]
  simp only [Nat.mul_add, Nat.mul_one, Nat.add_assoc]

/-- Number of bits in the full label, counting also the mask and dirty target. -/
def width (p : ℕ) : ℕ := 2^p + (1+p) + (2^p+1)

theorem label_card (p : ℕ) : Fintype.card (Label p) = 2^(width p) := by
  simp [Label, width, pow_add, Nat.mul_assoc]

end PathPrinting.Physical.Priority
