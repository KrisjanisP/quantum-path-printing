module

public import PathPrinting.SightFit
public import PathPrinting.ReadLoop

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph GraphFlow Flow Confidence Forest

abbrev Frame (V : Type) := (V × V) × Reading

variable {V : Type} [Fintype V] {G D : SimpleGraph V} {x y u a b : V}
  {p : D.Walk x y} {l : D.Walk a b} {C : Dial V} {R : Rules}
  {L j i : ℕ} {T B M Z : ℝ} {r : Reading} {e : D.edgeSet}

namespace Dial

def go (R : Rules) (B : ℝ) (s : Frame V) : Bool := decide (R.D₀*B < s.2.hat)

def fire (C : Dial V) (D : SimpleGraph V) (R : Rules) (m : ℕ) (s : Frame V) (w : ℝ) :=
  guarded (turn R.q) s.2.hat s.2.z
    ((meter C.P C.c s.2.H C.i D s.1.1 s.1.2).jump (Search.net D)
      (bandEdges C.P C.c s.2.H C.i D s.1.1 s.1.2) s.2.z w (m+1) () (fun _ => ()))

def advance (C : Dial V) (D : SimpleGraph V) (R : Rules) (m : ℕ) (s : Frame V) :=
  C.fire D R m s (turn R.q/128*s.2.hat)

def optional (C : Dial V) (D : SimpleGraph V) (R : Rules) (B : ℝ) (m : ℕ) (s : Frame V) :=
  if R.B₀ ≤ B ∧ R.a*B ≤ s.2.hat then C.fire D R m s (R.b*B) else PMF.pure (some s.1)

def loop (C : Dial V) (D : SimpleGraph V) (R : Rules) (B : ℝ) (m n : ℕ) (x y u : V) :=
  monitored (C.survey D u) (go R B) (C.advance D R m) n (x,y)

def conclude (C : Dial V) (D : SimpleGraph V) (R : Rules) (B : ℝ) (m : ℕ) :
    Option (Frame V) → PMF (Option (V × V))
  | none => PMF.pure none
  | some s => C.optional D R B m s

def test (C : Dial V) (D : SimpleGraph V) (R : Rules) (B : ℝ) (m n : ℕ) (x y : V)
    (e : D.edgeSet) (u : V) : PMF Bool :=
  ((C.loop D R B m n x y u).bind (C.conclude D R B m)).bind (decidePair u (C.final D e u))

namespace Installed
variable (h : C.Installed G p R L T)
include h

theorem err_nonneg : 0 ≤ C.err := by
  have := h.clock.precision.pos
  have := h.clock.precision.risk
  unfold err drawErr
  positivity

theorem read_nonneg : 0 ≤ C.readRisk := by
  have := h.clock.precision.risk
  unfold readRisk heightRisk
  positivity

theorem end_nonneg : 0 ≤ C.endRisk := by
  have := h.clock.precision.risk
  unfold endRisk heightRisk
  positivity

end Installed

namespace Seen
variable (A : C.Seen l R L u j r) (h : C.Installed G p R L T) (hs : C.Precise R)
include A h hs

theorem floor (hl : l.IsSubwalk p) (hb : 1 ≤ B) (ha : R.D₀*B < r.hat) :
    R.D₀*B/2 ≤ spanSize D (a,b) := by
  rw [spanSize,← length_eq_dist_of_subwalk h.shortest hl]
  exact (A.running h hs hb ha).1

theorem wrong_step (hl : l.IsSubwalk p) (hb : 1 ≤ B) (ha : R.D₀*B < r.hat)
    (hr : IsResistance D x y Z) (hB : (p.length:ℝ)-Z ≤ B) (m : ℕ) :
    miss (C.advance D R m ((a,b),r)) (progress (spanSize D) (truePair p) True (a,b)) ≤
      chargeSlope B R.γ (fractionFloor R.q)*(1/spanSize D (a,b)) +
        chargeBase R.γ (fractionFloor R.q) C.err (R.tail m) := by
  obtain ⟨_,hk,hroom,hw,hd⟩ := A.running h hs hb ha
  have hc : 128*(turn R.q/128*r.hat) ≤ turn R.q*r.hat := by linarith
  let W := A.sight h hs hl hw hc hd m
  have hg := hs.fit.gamma
  have hκ := hs.fit.fraction_pos
  have hb' : 0 < B := by linarith
  have ht := hs.fit.tail_nonneg m
  have he := h.err_nonneg
  have hhat : 0 < r.hat := by nlinarith [hs.fit.cutoff]
  change miss W.law _ ≤ _
  rw [Sight.law,guarded]
  split
  · rename_i hpass
    let Q : Round l Unit R.γ B (fractionFloor R.q) C.drawErr (3*C.P.η) (R.tail m) :=
      ⟨_,W.F,W.f,W.T,W.μ,W.w,W.z,turn R.q,W.hat,W.m,W.start,W.next,
        W.bracket,W.lower,W.wide,by change turn R.q/128*r.hat = turn R.q*r.hat/128; ring,
        hs.fit.small.trans (by norm_num),hhat,W.resistance,hpass.1,hpass.2,hroom,hk,
        W.precision,W.exhaust⟩
    exact Q.advances h.shortest hr hB hl hg hκ hb'.le he
  · rw [miss_pure (show progress (spanSize D) (truePair p) True (a,b) none from trivial)]
    unfold chargeSlope chargeBase spanSize
    positivity

theorem good_step (ht : Tracks p i B R.q l j) (hu : p.getVert i = u)
    (hpr : Protected p (Search.net D) e R.D B R.ξ R.q M i)
    (hb : 1 ≤ B) (ha : R.D₀*B < r.hat)
    (hr : IsResistance D x y Z) (hB : (p.length:ℝ)-Z ≤ B) (m : ℕ) :
    miss (C.advance D R m ((a,b),r)) (progress (spanSize D) (tracking p i B R.q) False (a,b)) ≤
      chargeSlope (R.ξ*B) R.γ (fractionFloor R.q)*(1/spanSize D (a,b)) +
        (if R.D*B ≤ spanSize D (a,b) then
          chargeSlope B R.γ (fractionFloor R.q)*(1/spanSize D (a,b)) else 0) +
        chargeBase R.γ (fractionFloor R.q) C.err (R.tail m) := by
  obtain ⟨_,hk,hroom,hw,hd⟩ := A.running h hs hb ha
  have hc : 128*(turn R.q/128*r.hat) ≤ turn R.q*r.hat := by linarith
  let W := A.sight h hs ht.1 hw hc hd m
  have hz : W.aimed j := (A.aim ht.2.1.1 (ht.2.1.2.1.trans hu)).trans
    (A.controlled h hs hw hc hd m).1
  have hp := p.isPath_of_length_eq_dist h.shortest
  obtain ⟨F,hF,_⟩ := exists_electric_le_path D (Search.net D) (Search.net_ok D) p hp
  have hle := (electric_resistance _ (Search.net_ok D) hr.2.1.distinct hF).2.2 _ hr.2.1
  have hgap : (l.length:ℝ)-energy W.F ≤ B :=
    (inherit_loss (Search.net_ok D) hp hF l ht.1 W.bracket.electric).trans (by linarith)
  exact (W.tracked ht hs.fit.pos hs.fit.small hz hroom hgap).trans
    (W.local_price ht hpr h.shortest (by linarith) hs.fit.loss.le hgap
      hs.fit.fraction_pos hk h.err_nonneg)

end Seen
end Dial
end PathPrinting.Electrical
