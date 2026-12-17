module

public import PathPrinting.MaskDraw

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Thin.Plan
open Kruskal SimpleGraph Electrical Paid

variable {n q : ℕ} [NeZero n] {P : Plan} {G : SimpleGraph (Fin n)} {x y : Fin n}
    {C : Dial (Fin n)} {b : Mask n q} {r ν δ A : ℝ} {a B X Y R M : ℕ}

def lightRisk (P : Plan) (n : ℕ) (δ : ℝ) :=
  (n:ℝ)*((5*P.w+3:ℕ)*((P.j:ℝ)*δ))

def error (P : Plan) (n : ℕ) (δ η : ℝ) :=
  allRisk n P.w P.j δ + enlargedRisk n P.w (P.j+P.l) δ + P.calls*η

def loss (P : Plan) (n B : ℕ) (r δ η : ℝ) :=
  allRisk n P.w P.j δ + P.lightRisk n δ + P.J*r^P.j + ((5*P.w+3)*B:ℕ)*r^P.l +
    enlargedRisk n P.w (P.j+P.l) δ + P.calls*η

def bill (P : Plan) (q k : ℕ) (A : ℝ) :=
  k*(((P.j*q:ℕ):ℝ)+(P.l*q:ℕ)+P.calls*A)

/-- The first graph never inspects the late tape. The only
probability hypothesis is a one-layer law on fixed edge sets. -/
theorem Sized.boundaries (s : P.Sized n a r ν B X Y R) (h : Layer b r ν δ a)
    (hc : (P.roll b).Setup C G x y M R A) (k : ℕ) :
    Meets (P.run b C G x y k) (Trial True (Balanced G x y P.w)) (P.bill q k A)
      (k*P.error n δ C.P.η+(P.loss n B r δ C.P.η)^k) := by
  have hr : 0 ≤ r := by linarith [h.rate.1]
  have hd := h.risk
  have hw : Bounded (core G x y) P.w := hc.rank
  obtain ⟨W,hW⟩ := kit_exists hw s.backup
  have hl : Meets (P.roll b).first (fun z => Light W B ((P.roll b).old z))
      (P.j*q:ℕ) (P.lightRisk n δ) :=
    draw_meets _ (h.light (s.old_drift h.rel) hW s.label s.old_fits s.light)
  have hu := (draw_runs G C.c P.j q).2
  have hv := (draw_runs G C.c P.l q).2
  exact Roll.boundaries hc hW hu hv (allRisk_nonneg hd)
    (show 0 ≤ P.lightRisk n δ by unfold lightRisk; positivity)
    (enlargedRisk_nonneg hd) (pow_nonneg hr P.j) (pow_nonneg hr P.l)
    (s.start h hw hc.near) hl (s.final_risk h hw) (s.extends_all b)
    (s.old_edge h) (fun u e he _ => s.new_edge h u e he) k

/-- Amplification requires a bound on the loss of a live attempt.
In particular exhaustion is a failure, even if all trials rejected. -/
theorem Sized.amplify (s : P.Sized n a r ν B X Y R) (h : Layer b r ν δ a)
    (hc : (P.roll b).Setup C G x y M R A) (k : ℕ)
    (hl : P.loss n B r δ C.P.η ≤ 1/2) :
    Meets (P.run b C G x y k) (fun z => ∃ ab, z = some ab ∧ Balanced G x y P.w ab)
      (P.bill q k A) (k*P.error n δ C.P.η+(1/2:ℝ)^k) := by
  have hr : 0 ≤ r := by linarith [h.rate.1]
  have hd := h.risk
  have he := hc.clock.precision.risk
  have h₀ : 0 ≤ P.loss n B r δ C.P.η := by
    unfold loss lightRisk enlargedRisk allRisk pairRisk
    positivity
  apply (s.boundaries h hc k).weaken _ le_rfl
    (add_le_add le_rfl (pow_le_pow_left₀ h₀ hl k))
  rintro (_|ab) hs
  · exact (hs trivial).elim
  · exact ⟨ab,rfl,hs⟩

end PathPrinting.Blocks.Thin.Plan
