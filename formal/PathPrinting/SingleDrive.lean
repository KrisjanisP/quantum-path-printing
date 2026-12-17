module

public import PathPrinting.SingleRound

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Search

open Dialogue
variable {V : Type} [Fintype V] {G : SimpleGraph V} (Q : Search G) (n k : ℕ) (i : Q.Clock)

/-- The continuation of a round retains only its remaining fuel, clock
and endpoint pair. No saved replies are consulted by the next round. -/
def driveScan : ℕ → V → V → Q.Scan n k (Option (V × V))
  | 0, _, _ => .stop none
  | l+1, x, y =>
    if h : l < rounds V then
      (Q.roundScan n k i ⟨l,h⟩ x y).bind fun z =>
        match z with
        | none => .stop none
        | some (true,u,v) => .stop (some (u,v))
        | some (false,u,v) => driveScan l u v
    else .stop none

def drivePart (l : ℕ) (a : Q.Address n k) :=
  ∃ f : Fin (rounds V), f.val < l ∧ Q.roundPart n k f a

theorem drive_block (l : ℕ) (x y : V) :
    (Q.driveScan n k i l x y).Block (Q.drivePart n k l) (l*Q.roundCost n k i) := by
  induction l generalizing x y with
  | zero => exact .stop _ _ _
  | succ l ih =>
    rw [driveScan,Nat.succ_mul,add_comm (l*_)]
    split
    · rename_i h
      apply (Q.round_block n k i ⟨l,h⟩ x y).bind (T := Q.drivePart n k l)
      · rintro (_|⟨_|_,u,v⟩)
        · exact .stop _ _ _
        · exact ih u v
        · exact .stop _ _ _
      · exact fun _ ha => ⟨⟨l,h⟩,Nat.lt_succ_self _,ha⟩
      · rintro _ ⟨f,hf,ha⟩
        exact ⟨f,by omega,ha⟩
      · rintro _ ⟨_,ha⟩ ⟨f,hf,_,hb⟩
        have he := (Prod.mk.inj (Option.some.inj (ha.symm.trans hb))).1
        have : l = f.val := congrArg Fin.val he
        omega
    · exact .stop _ _ _

theorem drive_eval (l : ℕ) (x y : V) (hl : l ≤ rounds V)
    (w : Q.Observations k × Q.Samples) :
    (Q.driveScan n k i l x y).eval w =
      drive Q.P (Q.ask w.1 i) (Q.trySplit w.1 w.2 i) l x y := by
  induction l generalizing x y with
  | zero => rfl
  | succ l ih =>
    rw [driveScan,dite_eq_left (show l < rounds V from hl),eval_bind,roundScan,eval_bind,
      hit_eval,drive]
    simp only
    cases Q.ask w.1 i l false x y with
    | false => rfl
    | true =>
      simp only [ite_true,eval_bind,split_eval]
      cases Q.trySplit w.1 w.2 i l x y with
      | none => rfl
      | some uv =>
        rcases uv with ⟨u,v⟩
        rw [decideSplit,eval_bind,hit_eval]
        simp only
        cases Q.ask w.1 i l true x u with
        | true => exact ih x u (by omega)
        | false =>
          cases hp : Q.P s(u,v) with
          | true => rfl
          | false => exact ih v y (by omega)

theorem follow_block (x y : V) :
    (Q.driveScan n k i (rounds V) x y).Block (Q.drivePart n k (rounds V))
      (Q.followCost n k i) := by
  rw [show Q.followCost n k i = rounds V*Q.roundCost n k i by
    unfold followCost roundCost followTests splitCost; ring]
  exact Q.drive_block n k i _ x y

end PathPrinting.Forest.Search
