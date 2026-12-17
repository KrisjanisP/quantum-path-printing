module

public import PathPrinting.ArborPriority
public import PathPrinting.ArborMasksBit

@[expose] public section
namespace PathPrinting.Physical.Reciprocal

variable {n u p : ℕ}

/-- The row flag wires supply the mask; there is no separate mask bank. -/
abbrev JoinLabel (u p : ℕ) := Rows u p × Priority.Target p × Priority.Carry p

def priorityRun (c : Priority.Code p) (z : JoinLabel u p) : JoinLabel u p :=
  (z.1, (c.run (mask z.1, z.2)).2)

theorem priorityRun_reverse (c : Priority.Code p) (z : JoinLabel u p) :
    priorityRun c.reverse (priorityRun c z) = z := by
  let a : Priority.Label p := (mask z.1, z.2)
  change (z.1, (Priority.Code.run c.reverse (mask z.1, (c.run a).2)).2) = z
  rw [show (mask z.1, (c.run a).2) = c.run a from
    Prod.ext (Priority.Code.run_mask c a).symm rfl, Priority.Code.reverse_run]

/-- Lift a priority code by borrowing the unchanged mask from the rows. -/
def priorityPerm (c : Priority.Code p) : Equiv.Perm (JoinLabel u p) where
  toFun := priorityRun c
  invFun := priorityRun c.reverse
  left_inv := priorityRun_reverse c
  right_inv z := by
    simpa only [List.reverse_reverse] using priorityRun_reverse c.reverse z

abbrev JoinGate (u p : ℕ) := Gate u p ⊕ Priority.Gate p

def joinAct : JoinGate u p → JoinLabel u p → JoinLabel u p
  | .inl g, z => (act g z.1, z.2)
  | .inr g, z => priorityRun [g] z

def joinRun (c : List (JoinGate u p)) (z : JoinLabel u p) : JoinLabel u p :=
  c.foldl (fun z g => joinAct g z) z

private theorem joinRun_append (c d : List (JoinGate u p)) (z : JoinLabel u p) :
    joinRun (c ++ d) z = joinRun d (joinRun c z) := List.foldl_append

private theorem joinRun_rows (c : Code u p) (z : JoinLabel u p) :
    joinRun (c.map Sum.inl) z = (run c z.1, z.2) := by
  induction c generalizing z with
  | nil => rfl
  | cons g c ih => exact ih (act g z.1, z.2)

private theorem joinRun_priority (c : Priority.Code p) (z : JoinLabel u p) :
    joinRun (c.map Sum.inr) z = priorityRun c z := by
  induction c generalizing z with
  | nil => rfl
  | cons g c ih =>
    change joinRun (c.map Sum.inr) (priorityRun [g] z) = priorityRun (g :: c) z
    rw [ih]
    let a : Priority.Label p := (mask z.1, z.2)
    change (z.1, (Priority.Code.run c (mask z.1, (g.act a).2)).2) =
      (z.1, (Priority.Code.run c (g.act a)).2)
    rw [show (mask z.1, (g.act a).2) = g.act a from
      Prod.ext (Priority.Code.run_mask [g] a).symm rfl]

/-- Compute the equality flags, scan them in order, and uncompute them. -/
def joinCode (u p : ℕ) : List (JoinGate u p) :=
  (code u p).map Sum.inl ++ (Priority.program p).map Sum.inr ++
    (code u p).reverse.map Sum.inl

def joinPerm (u p : ℕ) : Equiv.Perm (JoinLabel u p) :=
  ((perm (code u p)).prodCongr (Equiv.refl _)).trans
    ((priorityPerm (Priority.program p)).trans
      ((perm (code u p).reverse).prodCongr (Equiv.refl _)))

theorem joinRun_eq_perm (z : JoinLabel u p) :
    joinRun (joinCode u p) z = joinPerm u p z := by
  rw [joinCode, joinRun_append, joinRun_append, joinRun_rows, joinRun_priority, joinRun_rows]
  rfl

theorem join_run (h : n ≤ 2^u) (x : Fin n) (y : Fin (2^p) → Word (1+u))
    (t : Priority.Target p) :
    joinRun (joinCode u p) (setup h x y, t, zero (2^p+1)) =
      (setup h x y, xorWord t (flagged (digits p)
        ((List.finRange (2^p)).find? (fun i => readFlag h (y i) = some x))), zero (2^p+1)) := by
  rw [joinRun_eq_perm]
  change (run (code u p).reverse (run (code u p) (setup h x y)),
    ((Priority.program p).run (Priority.blank (mask (run (code u p) (setup h x y))) t)).2) = _
  rw [undo, Priority.program_run]
  simp only [Priority.blank, Priority.answer, mask_eq]

/-- Gate counts for both row passes and the priority program, not for `setup`. -/
theorem join_length_sum (u p : ℕ) :
    (joinCode u p).length = (code u p).length + (Priority.program p).length +
      (code u p).reverse.length := by
  simp only [joinCode, List.length_append, List.length_map]

theorem join_length (u p : ℕ) : (joinCode u p).length = 2^p * (4*u+p+9) := by
  rw [join_length_sum, List.length_reverse, code_length, Priority.program_length]
  ring

theorem join_card (u p : ℕ) : Fintype.card (JoinLabel u p) = 2 ^ ((3*u+6)*2^p + p+2) := by
  change Fintype.card (Rows u p × Priority.Target p × Priority.Carry p) = _
  rw [Fintype.card_prod, Fintype.card_prod, rows_card]
  simp only [Priority.Target, Priority.Carry, Word, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool, ← pow_add]
  congr 1
  ring

theorem join_card_le (u p : ℕ) :
    Fintype.card (JoinLabel u p) ≤ 2 ^ ((3*u+8)*2^p) := by
  have hp := Nat.lt_two_pow_self (n := p)
  rw [join_card]
  apply Nat.pow_le_pow_right (by decide)
  rw [show (3*u+8)*2^p = (3*u+6)*2^p + 2*2^p by ring]
  omega

end PathPrinting.Physical.Reciprocal
