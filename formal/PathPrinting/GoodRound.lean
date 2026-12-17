module

public import PathPrinting.GoodPair

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph Flow GraphFlow Confidence

variable {V S : Type} [Fintype V] {G : SimpleGraph V} {x y a b : V}
  {p : G.Walk x y} {l : G.Walk a b} {i j : ℕ} {N : Net V G.edgeSet}
  {e : G.edgeSet} {D B ξ q M γ κ ε η τ : ℝ}

/-- A certificate for the reported quantities before the steering
test. Neither the decision nor the two bands consult the position j. -/
structure Sight (l : G.Walk a b) (N : Net V G.edgeSet) (S : Type) (q γ ε η τ : ℝ) where
  F : G.edgeSet → ℝ
  f : V → ℝ
  T : BandTest V S
  μ : PMF (Option G.edgeSet)
  w : ℝ
  z : ℝ
  hat : ℝ
  m : ℕ
  start : S
  next : V → S
  bracket : Bracket l N F f T μ w γ ε η
  lower : γ*l.length ≤ energy F
  wide : 64 ≤ w
  room : 128*w ≤ turn q*hat
  resistance : |hat-energy F| ≤ w/8
  precision : ε + η ≤ hitRate γ w l.length
  exhaust : (1-hitRate γ w l.length)^m ≤ τ

def guarded (t hat z : ℝ) (jump : PMF (Option (V × V))) :=
  if t*hat ≤ z ∧ z ≤ (1-t)*hat then jump else PMF.pure none

namespace Sight
variable (A : Sight l N S q γ ε η τ)

def law := guarded (turn q) A.hat A.z (A.T.jump N A.μ A.z A.w A.m A.start A.next)

def aimed (j : ℕ) := |A.z-voltage l A.f j| ≤ A.w/8

def risk := jumpRisk γ A.w l.length (energy A.F) (ε+η) A.m

theorem narrow (h : Tracks p i B q l j) (ht : 0 < turn q) (ht' : turn q ≤ 1/16)
    (hz : A.aimed j) (hd : (l.length:ℝ)-energy A.F ≤ A.w/100) :
    miss A.law (fun s => s ∈ some '' {u | Narrow l (voltage l A.f) A.z A.w u.1 u.2}) ≤
      A.risk := by
  have hs := h.steers A.bracket.profile ht ht' A.wide A.room A.resistance hz hd
  rw [law,guarded,ite_eq_left hs]
  exact A.bracket.narrow A.wide A.room A.resistance hs.1 hs.2 hd A.precision A.m A.start A.next

theorem price {b : ℝ} (hb : 0 ≤ b) (hd : (l.length:ℝ)-energy A.F ≤ b)
    (hk : 0 < κ) (hw : κ*energy A.F ≤ A.w) (he : 0 ≤ ε+η) :
    A.risk ≤ chargeSlope b γ κ * (1/(l.length:ℝ)) + chargeBase γ κ (ε+η) τ := by
  have hg := A.bracket.samples.rate
  have hn := A.bracket.samples.pos
  have hr := lt_of_lt_of_le (mul_pos hg hn) A.lower
  have hw' : 0 < A.w := by linarith [A.wide]
  have h2 := loop_price (ξ := τ) hr hw' hg hk hb he hd A.lower hw
  have h3 : 4096*b/(γ*κ)*(1/energy A.F) ≤ chargeSlope b γ κ*(1/l.length) := by
    apply le_trans (mul_le_mul_of_nonneg_left
      (one_div_le_one_div_of_le (mul_pos hg hn) A.lower) (by positivity : 0 ≤ 4096*b/(γ*κ)))
    unfold chargeSlope
    exact le_of_eq (by ring)
  unfold risk jumpRisk lossRate chargeBase
  linarith only [A.exhaust,h2,h3]

theorem tracked (h : Tracks p i B q l j) (ht : 0 < turn q) (ht' : turn q ≤ 1/16)
    (hz : A.aimed j) (hwide : 100*B ≤ A.w) (hd : (l.length:ℝ)-energy A.F ≤ B) :
    miss A.law (progress (spanSize G) (tracking p i B q) False (a,b)) ≤ A.risk := by
  have hs : spanSize G (a,b) = (l.length:ℝ) := by simp [spanSize,A.bracket.shortest]
  apply le_trans _ (A.narrow h ht ht' hz (by linarith))
  apply miss_mono
  rintro _ ⟨⟨u,v⟩,huv,rfl⟩
  obtain ⟨hts,hlen⟩ := h.next A.bracket.shortest huv hz A.wide hwide
  refine ⟨hts,?_⟩
  rw [hs]
  have hp := path_deficit_nonneg N A.bracket.orient l
    (l.isPath_of_length_eq_dist A.bracket.shortest) A.bracket.electric
  have hhat : 0 ≤ A.hat := nonneg_of_mul_nonneg_right
    (by linarith [A.room,A.wide] : 0 ≤ turn q*A.hat) ht
  have := mul_le_of_le_one_left hhat (show turn q ≤ 1 by linarith)
  linarith [A.room,A.wide,(abs_le.mp A.resistance).2]

theorem local_price (h : Tracks p i B q l j) (hpr : Protected p N e D B ξ q M i)
    (hp : p.length = G.dist x y) (hb : 0 ≤ B) (hx : 0 ≤ ξ)
    (hd : (l.length:ℝ)-energy A.F ≤ B)
    (hk : 0 < κ) (hw : κ*energy A.F ≤ A.w) (he : 0 ≤ ε+η) :
    A.risk ≤ chargeSlope (ξ*B) γ κ * (1/spanSize G (a,b)) +
      (if D*B ≤ spanSize G (a,b) then chargeSlope B γ κ * (1/spanSize G (a,b)) else 0) +
      chargeBase γ κ (ε+η) τ := by
  rw [show spanSize G (a,b) = (l.length:ℝ) by simp [spanSize,A.bracket.shortest]]
  split
  · have hg := A.bracket.samples.rate
    have hpos : 0 ≤ chargeSlope (ξ*B) γ κ * (1/l.length) := by unfold chargeSlope; positivity
    linarith [A.price hb hd hk hw he]
  · rename_i hne
    have hl := hpr.loss hp h.1 h.2.1 (le_of_not_ge hne) A.bracket.electric
    rw [add_zero]
    exact A.price (by positivity) hl.le hk hw he

end Sight
end PathPrinting.Electrical
