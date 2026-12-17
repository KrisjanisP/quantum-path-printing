module

public import PathPrinting.PortalLedger
public import PathPrinting.PortalChain

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Portal
open Paid
variable {V X : Type} [LinearOrder V] {M : Pricing} {A : ℕ} {read : Survey V X}

private theorem chain_runs {Y Z : Type} {p : Paid Y} {f : Y → Paid Z} {B : ℕ}
    (h : Builds M p ∧ Bound p A) (hf : ∀ z, Builds M (f z) ∧ Bound (f z) B) :
    Builds M (p.seq f) ∧ Bound (p.seq f) (A+B) :=
  ⟨h.1.seq fun z => (hf z).1,h.2.seq fun z => (hf z).2⟩

theorem search_runs (hr : ∀ es u v, Builds M (read es u v) ∧ Bound (read es u v) A)
    (a b : V) (H w k : ℕ) (es : List (Sym2 V)) (hk : es.length+k ≤ w+1) :
    Builds M (search read a b H k es) ∧
      Bound (search read a b H k es) (k*(width w*(width w*A))) := by
  induction k generalizing es with
  | zero => exact ⟨Builds.ret _ _,ret_bound _ _⟩
  | succ k ih =>
    have hc : (points a b es).card ≤ width w :=
      (points_card ..).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (by omega)) 2)
    obtain ⟨hb,hl⟩ := pass_runs (hr es) a b es H
    rw [search,Nat.succ_mul,add_comm]
    refine chain_runs ⟨hb,hl.weaken (by gcongr)⟩ ?_
    rintro (_|e|t)
    · exact ⟨Builds.ret _ _,ret_bound _ _⟩
    · exact ih _ (by rw [List.length_cons]; omega)
    · exact ⟨Builds.ret _ _,ret_bound _ _⟩

/-- This bound counts inspections on every branch, including when a
faulty reply requests the deletion of an absent or repeated edge. -/
theorem route_runs (hr : ∀ es u v, Builds M (read es u v) ∧ Bound (read es u v) A)
    (a b : V) (H w : ℕ) :
    Builds M (route read a b H w) ∧ Bound (route read a b H w) (tests w*A) := by
  simpa only [route,tests,mul_assoc] using search_runs hr a b H w (w+1) [] (by simp)

end PathPrinting.Blocks.Portal
