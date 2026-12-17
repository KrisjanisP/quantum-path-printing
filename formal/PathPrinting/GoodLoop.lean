module

public import PathPrinting.GoodRound

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph Flow GraphFlow Confidence

variable {V S : Type} [Fintype V] {G : SimpleGraph V} {x y : V}
  {p : G.Walk x y} {i : ℕ} {N : Net V G.edgeSet} {F : G.edgeSet → ℝ}
  {e : G.edgeSet} {D B ξ q M γ ε η τ D₀ : ℝ}

def fractionFloor (q : ℝ) := turn q/128/2

def loopAllowance (n : ℕ) (D D₀ B ξ q γ err τ : ℝ) :=
  chargeSlope (ξ*B) γ (fractionFloor q) * (16/(15*(D₀*B/2))) +
    chargeSlope B γ (fractionFloor q) * (16/(15*(D*B))) +
    Nat.clog 2 (n+1)*chargeBase γ (fractionFloor q) err τ

/-- Every active observation on a tracked path has the prescribed
width and an accurate tail estimate. A steering rejection counts as
failure here. No law is prescribed once the step has been lost. -/
def Active (p : G.Walk x y) (N : Net V G.edgeSet) (S : Type) (i : ℕ) (B q γ ε η τ D₀ : ℝ)
    (go : V × V → Bool) (step : V × V → PMF (Option (V × V))) :=
  ∀ (s : V × V) (l : G.Walk s.1 s.2) (j : ℕ), Tracks p i B q l j → go s = true →
    ∃ A : Sight l N S q γ ε η τ, step s = A.law ∧ A.aimed j ∧
      A.w = turn q/128*A.hat ∧ D₀*B < A.hat

theorem Active.shrinks {go : V × V → Bool} {step : V × V → PMF (Option (V × V))}
    (run : Active p N S i B q γ ε η τ D₀ go step)
    (hpr : Protected p N e D B ξ q M i) (hp : p.length = G.dist x y)
    (hF : Electric N x y F) (hb : 1 ≤ B) (hB : (p.length:ℝ)-energy F ≤ B)
    (ht : 0 < turn q) (ht' : turn q ≤ 1/16) (hg : 0 < γ) (hd : 0 < D)
    (hx : 0 ≤ ξ) (he : 0 ≤ ε+η) (hτ : 0 ≤ τ) (hD : 100 ≤ turn q/128*D₀) :
    LocalShrinks go step (spanSize G) (tracking p i B q) False (D₀*B/2) (D*B)
      (chargeSlope (ξ*B) γ (fractionFloor q)) (chargeSlope B γ (fractionFloor q))
      (chargeBase γ (fractionFloor q) (ε+η) τ) := by
  have hB' : 0 < B := by linarith
  have hk : 0 < turn q/128 := by positivity
  have hκ : 0 < fractionFloor q := by unfold fractionFloor; positivity
  have hD' : 0 < D₀ := pos_of_mul_pos_right (by linarith : 0 < turn q/128*D₀) hk.le
  have width {s : V × V} {l : G.Walk s.1 s.2} (A : Sight l N S q γ ε η τ)
      (hw : A.w = turn q/128*A.hat) (ha : D₀*B < A.hat) :
      D₀*B/2 ≤ spanSize G s ∧ fractionFloor q*energy A.F ≤ A.w ∧ 100*B ≤ A.w ∧ 64 ≤ A.w := by
    have hr := sub_nonneg.mp (path_deficit_nonneg N A.bracket.orient l
      (l.isPath_of_length_eq_dist A.bracket.shortest) A.bracket.electric)
    rw [spanSize,← A.bracket.shortest,hw]
    exact active_width hk (by linarith) hb hD (by rw [← hw]; exact A.resistance) hr ha
  refine ⟨by positivity,by positivity,by unfold chargeSlope; positivity,
    by unfold chargeSlope; positivity,by unfold chargeBase; positivity,?_,?_⟩
  · rintro s ⟨l,j,h⟩ hgo
    obtain ⟨A,_,_,hw,ha⟩ := run s l j h hgo
    exact (width A hw ha).1
  · rintro s ⟨l,j,h⟩ hgo
    obtain ⟨A,hl,hz,hw,ha⟩ := run s l j h hgo
    obtain ⟨_,hfrac,hroom,_⟩ := width A hw ha
    have hgap := (inherit_loss A.bracket.orient (p.isPath_of_length_eq_dist hp) hF l h.1
      A.bracket.electric).trans hB
    rw [hl]
    exact (A.tracked h ht ht' hz hroom hgap).trans
      (A.local_price h hpr hp hB'.le hx hgap hκ hfrac he)

theorem Active.survive {go : V × V → Bool} {step : V × V → PMF (Option (V × V))}
    (run : Active p N S i B q γ ε η τ D₀ go step)
    (hpr : Protected p N e D B ξ q M i) (hp : p.length = G.dist x y)
    (hF : Electric N x y F) (hb : 1 ≤ B) (hB : (p.length:ℝ)-energy F ≤ B)
    (ht : 0 < turn q) (ht' : turn q ≤ 1/16) (hg : 0 < γ) (hd : 0 < D)
    (hx : 0 ≤ ξ) (he : 0 ≤ ε+η) (hτ : 0 ≤ τ) (hD : 100 ≤ turn q/128*D₀)
    (n : ℕ) (hn : p.length ≤ n) :
    miss (retryJump go step (Nat.clog 2 (n+1)) (x,y))
      (stopped go (tracking p i B q) False) ≤ loopAllowance n D D₀ B ξ q γ (ε+η) τ := by
  have hh := run.shrinks hpr hp hF hb hB ht ht' hg hd hx he hτ hD
  have hD' : 2 ≤ D₀ := by nlinarith
  exact hh.logarithmic n (x,y) hpr.start (Nat.cast_le.mpr (hp.symm.trans_le hn)) (by nlinarith)

end PathPrinting.Electrical
