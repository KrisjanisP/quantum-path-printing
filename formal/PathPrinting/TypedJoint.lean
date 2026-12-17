module

public import PathPrinting.TypedAccess

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Spool
open Paid Ten

variable {V : Type} {l n cap K : ℕ} {R : Rules} {p : RawLog V}

theorem Account.permutations (h : Account l R n cap p) :
    ∀ z ∈ p.support, z.1.2.perms ≤ (12*(l+1)+4)*z.2 := by
  intro z hz
  obtain ⟨⟨hs,_,hp⟩,ht,_,_⟩ := h z hz
  unfold DriverMeter.units at ht
  have hturn : z.1.2.turns ≤ z.2 := by omega
  have hscan : z.1.2.scans+z.1.2.checks ≤ z.2 := by omega
  rw [hp]
  apply (Nat.add_le_add (Nat.mul_le_mul_right _ hturn) (Nat.mul_le_mul_right _ hscan)).trans
  exact le_of_eq (by ring)

/-- Every field refers to one outcome. In particular there is no union
bound across separate tail events for the output and device counters. -/
def Joint (l : ℕ) (R : Rules) (n : ℕ) (p : RawLog V) (P : RawOutput V → Prop)
    (T δ : ℝ) :=
  Meets p (fun y =>
    P y.1.1 ∧ DriverMeter.Valid l y.2 ∧
    (y.2.turns + y.2.flips + y.2.checks : ℕ) ≤ T ∧
    (y.1.2 : ℝ) ≤ startup R n + (perEvent R n : ℝ)*(4*T+1) ∧
    (y.2.raw : ℝ) ≤ 6*((l:ℝ)+1)*T ∧
    (y.2.perms : ℝ) ≤ (12*((l:ℝ)+1)+4)*T ∧
    (amount y : ℝ) ≤ paidPrice l R n T) T δ

theorem Account.joint (h : Account l R n cap p) {P : RawOutput V → Prop} {T δ : ℝ}
    (hs : Meets p (fun y => P y.1.1) T δ) :
    Joint l R n p P T δ := by
  refine (Confidence.miss_support ?_).trans hs
  intro z hz hok
  obtain ⟨hv,ht,_,hw⟩ := h z hz
  refine ⟨⟨hok.1,hv,?_,?_,?_,?_,h.actual z hz hok.2⟩,hok.2⟩
  · refine le_trans ?_ hok.2
    rw [add_assoc]
    exact_mod_cast ht
  · have hw' : (z.1.1.2 : ℝ) ≤ startup R n + (perEvent R n : ℝ)*(4*z.2+1) := by
      exact_mod_cast hw
    exact hw'.trans (by gcongr; exact hok.2)
  · have hr : (z.1.2.raw : ℝ) ≤ 6*((l:ℝ)+1)*z.2 := by exact_mod_cast h.calls z hz
    exact hr.trans (by gcongr; exact hok.2)
  · have hp : (z.1.2.perms : ℝ) ≤ (12*((l:ℝ)+1)+4)*z.2 := by
      exact_mod_cast h.permutations z hz
    exact hp.trans (by gcongr; exact hok.2)

theorem Tracked.joint [Fintype V] {G : SimpleGraph V} {s t : V} {β α M W : ℝ}
    (h : Tracked G s t R n l K M W β α p) (w : G.Walk s t) (hp : w.IsPath)
    (hd : GraphFlow.DeletionCount w β) :
    w.length = G.dist s t ∧ Joint l R n p (Forest.Printed G s t)
      (successPrice n (G.dist s t) W) ((n:ℝ)^(-α)) := by
  obtain ⟨he,hs,_⟩ := h.success w hp hd
  exact ⟨he,h.account.joint hs⟩

end PathPrinting.Electrical.Spool
