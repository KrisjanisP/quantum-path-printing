module

public import PathPrinting.GuardCredit
public import PathPrinting.CellLaw
public import PathPrinting.TickCredit

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.CutPlan

open SimpleGraph
variable {V : Type} {G : SimpleGraph V} (Q : CutPlan G) (r L : ℕ)
  (lim : Limits) (B : ℕ)

def cellCredit (z : Option (Cell V lim B)) : ℕ :=
  match unpack Q r L z with
  | none => 0
  | some (x,_) => x.credit

theorem credit_store (x : Q.Control r L) {m : ℕ} (hm : m ≤ B) :
    Q.cellCredit r L lim B (x.store lim B m) ≤ x.credit := by
  rw [cellCredit,x.unpack_store lim B m hm]
  by_cases hx : x.Fits lim <;> simp [hx]

theorem start_credit : Q.cellCredit r L lim B ((Q.start r L).store lim B 0) ≤ 1 :=
  Q.credit_store r L lim B _ (Nat.zero_le _)

variable {Q r L} [Fintype V]

theorem Meter.tick_credit (D : Meter Q r L) (hL : 0 < Q.L) (write : Bool) :
    Scribe.Amortized (D.tick lim B write) (Q.cellCredit r L lim B) := by
  intro z v z' w h
  rw [Meter.tick] at h
  unfold cellCredit
  cases he : unpack Q r L z with
  | none => simp [he,Paid.ret] at h
  | some p =>
    rcases p with ⟨x,n⟩
    rw [he] at h
    dsimp only [Paid.send] at h
    obtain ⟨⟨_ | ⟨y,m,out⟩,k⟩,hy,hz⟩ := (PMF.mem_support_map_iff _ _ _).mp h
    · simp at hz
    · simp only [Prod.mk.injEq,Sum.inr.injEq] at hz
      rcases hz with ⟨⟨rfl,rfl⟩,rfl⟩
      have hm := (D.guard_slot B write x n y m out k hy).1
      exact (Nat.add_le_add_left (Q.credit_store r L lim B y hm) 1).trans
        (D.guard_credit hL B write x n y m out k hy)

end PathPrinting.Forest.CutPlan
