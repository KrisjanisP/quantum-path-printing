module

public import PathPrinting.ShotInteger
public import PathPrinting.ShotFlat

@[expose] public section
noncomputable section
namespace PathPrinting
open Paid Balls

namespace Electrical
open Ten

variable {V I : Type} [Fintype V] [Fintype I] {G : SimpleGraph V} {w : Bounds} {k d : ℕ}
  (S : Socket G I) (A : Kit) (room : w.Room A.P) (ha : A.InRange w) (c : V → ℕ) (x y : V)
  (rule : A.P.ClockRule)

/-- The measured preliminary exponent is clipped before constructing
the final calibration, even off support. Both scans use the base graph. -/
def Kit.prepareJob : Job (stock S c w) 0 1 0 (A.prepare G c x y) := by
  have hl := (le_max_left _ _).trans ha
  have hm := (le_max_right _ _).trans ha
  unfold prepare preliminary
  rw [seq_send]
  apply Job.seq (a := 0) (b := 0)
  · exact A.P.seekCounts S room Nat.one_pos c x y rule _ _ (by omega)
  intro i
  let j := min (2+i+A.P.exponent) A.b.K
  have hq : 10+j+A.P.exponent ≤ 5*w.N := by unfold j; omega
  exact ((A.P.indexJob S room Nat.one_pos c x y rule hq).map (Prod.mk j)).same
    (send_send _ _ _)

include room ha rule in
theorem Kit.prepare_receipt :
    ((A.prepareJob S room ha c x y rule).billed d).code.flat.law = (A.prepare G c x y).reveal := by
  rw [Job.law]
  simp only [stretch,one_mul]
  exact PMF.map_id _

variable {R : Rules} {g n : ℕ} {β α : ℝ} (h : Public R g n β α) (hk : 0 < k)

def Ten.Public.couponJob (z : (driver R g n).A.Setting) (hz : z.1 ≤ (driver R g n).A.b.K) :
    Job (stock S c (box R n)) d k 0 (coupons R g n G c x y z) := by
  let C := driver R g n
  have hm : 10+C.A.b.K+C.A.P.exponent ≤ 5*(box R n).N :=
    (le_max_right _ _).trans h.shot_range
  have hq : 10+z.1+C.A.P.exponent ≤ 5*(box R n).N :=
    (Nat.add_le_add_right (Nat.add_le_add_left hz _) _).trans hm
  apply Job.collect (a := 0)
  intro i
  exact (C.P i).indexJob S ⟨le_rfl,le_rfl⟩ hk c x y (clockRule R g n i) hq

include h hk in
theorem Ten.Public.couponJob_law (z : (driver R g n).A.Setting) (hz : z.1 ≤ (driver R g n).A.b.K)
    (u e : ℕ) (hu : u ≤ e) :
    ((h.couponJob S c x y hk z hz (d := d)).code.run u e).law =
      (stretch k (coupons R g n G c x y z)).timeout (e-u) :=
  Job.run_law _ u e hu

end Electrical
end PathPrinting
