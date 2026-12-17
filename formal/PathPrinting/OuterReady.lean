module

public import PathPrinting.OuterGate

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Outer
open Kruskal Electrical SimpleGraph Locality Balls Paid Inspection Portal Thin.Grid

def cutPrice (n w b : ℕ) (D : ℝ) (P : Settings) :=
  ((b:ℝ)+1)*unitPrice P D + trialPrice n w b P D

def cutRisk (b : ℕ) (P : Settings) := ((b:ℝ)+1)*P.batchRisk + trialRisk b P

theorem cut_nonneg (n w b : ℕ) (D : ℝ) (P : Settings) : 0 ≤ cutPrice n w b D P := by
  have := unit_nonneg P D
  unfold cutPrice trialPrice
  positivity

theorem cutRisk_nonneg {P : Settings} (hp : Precision P) (b : ℕ) : 0 ≤ cutRisk b P :=
  add_nonneg (mul_nonneg (by positivity) (batch_nonneg hp)) (trial_nonneg hp b)

variable {n w b U : ℕ} [NeZero n] {D σ γ : ℝ} {P : Settings}
    {G : SimpleGraph (Fin n)} {s t : Fin n} {d : Fin n → ℕ} {p : G.Walk s t}
    {f : Span p.length → Fin n → ℝ}

theorem Menu.reliable (z : Menu n w b) (r : Rules n w b U D P)
    (h : World p P d D σ γ f) (hw : Bounded (core G s t) w) :
    (z.engine P d G).Reliable p w
      (fun I => cutPrice n w b D P*loadAt d f I)
      (fun I => Portal.price w (bits b) U D P*loadAt d f I)
      (cutRisk b P) (Portal.hazard w (bits b) P) := by
  refine ⟨h.shortest,cutRisk_nonneg h.precise _,Portal.hazard_nonneg h.precise _ _,?_⟩
  intro I
  rw [cutPrice,add_mul,mul_assoc,cutRisk]
  change Meets (z.cut P d G _ _) _ _ _
  refine (gauge_meets h hw r.scale r.scan I).seq (trial_nonneg h.precise _) ?_
  intro i hi
  obtain ⟨e,he,hj⟩ := select_scale hi.fitted
  rw [he]
  exact z.probe_meets r h hw I e (by rw [hj]; exact hi.near)
    (by rw [hj,← h.length I]; exact hi.upper)

end PathPrinting.Blocks.Outer
