module

public import PathPrinting.BandSteps

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph Flow GraphFlow Confidence BandTest

variable {V S : Type} [Fintype V] {G : SimpleGraph V} {x y a b : V}
  {p : G.Walk x y} {γ B L κ ε η ξ R : ℝ}

def truePair (p : G.Walk x y) (u : V × V) :=
  ∃ q : G.Walk u.1 u.2, q.IsSubwalk p ∧ 0 < q.length

def spanSize (G : SimpleGraph V) (u : V × V) : ℝ := G.dist u.1 u.2

/-- Certificates for the accepted steering branch. All the quantities
that refer to the witness are outside `law`. The allowance ξ is for
exhausting one of the two bands. -/
structure Round (q : G.Walk a b) (S : Type) (γ B κ ε η ξ : ℝ) where
  N : Net V G.edgeSet
  F : G.edgeSet → ℝ
  f : V → ℝ
  T : BandTest V S
  μ : PMF (Option G.edgeSet)
  w : ℝ
  z : ℝ
  t : ℝ
  hat : ℝ
  m : ℕ
  start : S
  next : V → S
  bracket : Bracket q N F f T μ w γ ε η
  lower : γ*q.length ≤ energy F
  wide : 64 ≤ w
  scale : w = t*hat/128
  small : t ≤ 1
  positive : 0 < hat
  resistance : |hat-energy F| ≤ w/8
  left : t*hat ≤ z
  right : z ≤ (1-t)*hat
  room : 100*B ≤ w
  fraction : κ*energy F ≤ w
  precision : ε + η ≤ hitRate γ w q.length
  exhaust : (1-hitRate γ w q.length)^m ≤ ξ

def Round.law {q : G.Walk a b} (D : Round q S γ B κ ε η ξ) :=
  D.T.jump D.N D.μ D.z D.w D.m D.start D.next

def chargeSlope (B γ κ : ℝ) := 4096*B/(γ*κ)/γ
def chargeBase (γ κ ε ξ : ℝ) := 4096*ε/(γ^2*κ)+2*ξ

theorem Round.advances {q : G.Walk a b} (D : Round q S γ B κ ε η ξ)
    (hp : p.length = G.dist x y) (hR : IsResistance G x y R)
    (hB : (p.length:ℝ)-R ≤ B) (hq : q.IsSubwalk p)
    (hg : 0 < γ) (hk : 0 < κ) (hb : 0 ≤ B) (he : 0 ≤ ε+η) :
    miss D.law (progress (spanSize G) (truePair p) True (a,b)) ≤
      chargeSlope B γ κ*(1/spanSize G (a,b)) + chargeBase γ κ (ε+η) ξ := by
  have H := D.bracket
  obtain ⟨A,hA,_⟩ := exists_electric_le_path G D.N H.orient p (p.isPath_of_length_eq_dist hp)
  have hres := electric_resistance D.N H.orient (show x ≠ y from hR.2.1.distinct) hA
  have hle : R ≤ energy A := hres.2.2 _ hR.2.1
  have hd : (q.length:ℝ)-energy D.F ≤ B := by
    linarith [inherit_loss H.orient (p.isPath_of_length_eq_dist hp) hA q hq H.electric]
  have hgap : (q.length:ℝ)-energy D.F ≤ D.w/100 := by linarith [D.room]
  have hn := H.samples.pos
  have hr := lt_of_lt_of_le (mul_pos hg hn) D.lower
  have hw : 0 < D.w := by linarith [D.wide]
  have h1 := H.narrow D.wide (t := D.t) (by linarith [D.scale])
    D.resistance D.left D.right hgap D.precision D.m D.start D.next
  have hs : spanSize G (a,b) = (q.length:ℝ) := by simp [spanSize,H.shortest]
  refine le_trans (miss_mono ?_) (h1.trans ?_)
  · rintro _ ⟨⟨u,v⟩,huv,rfl⟩
    obtain ⟨l,hl,hpos,hlen,_⟩ :=
      H.shortens D.wide D.scale D.small D.positive D.resistance huv
    refine ⟨⟨l,hl.trans hq,hpos⟩,?_⟩
    rw [hs]
    have hlen' : spanSize G (u,v) ≤ l.length := Nat.cast_le.mpr (G.dist_le l)
    linarith [path_deficit_nonneg D.N H.orient q (q.isPath_of_length_eq_dist H.shortest) H.electric]
  · rw [hs]
    have h2 := loop_price (ξ := ξ) hr hw hg hk hb he hd D.lower D.fraction
    have h3 : 4096*B/(γ*κ)*(1/energy D.F) ≤ chargeSlope B γ κ*(1/q.length) := by
      apply le_trans (mul_le_mul_of_nonneg_left
        (one_div_le_one_div_of_le (mul_pos hg hn) D.lower) (by positivity : 0 ≤ 4096*B/(γ*κ)))
      unfold chargeSlope
      exact le_of_eq (by ring)
    unfold jumpRisk lossRate chargeBase
    linarith only [D.exhaust,h2,h3]

/-- At any true active pair the test may reject at steering, or may
execute a certified jump. Guards here are fixed functions of the pair.
No accuracy requirement is imposed after leaving the witness. -/
theorem loop_run (S : Type) (hp : p.length = G.dist x y) (hpos : 0 < p.length)
    (hR : IsResistance G x y R) (hB : (p.length:ℝ)-R ≤ B)
    (hg : 0 < γ) (hk : 0 < κ) (hb : 0 ≤ B) (he : 0 ≤ ε+η) (hx : 0 ≤ ξ)
    (hL : 1 ≤ L) (n : ℕ) (hn : p.length ≤ n)
    (go : V × V → Bool) (step : V × V → PMF (Option (V × V)))
    (active : ∀ s, truePair p s → go s = true → L ≤ spanSize G s)
    (run : ∀ s, truePair p s → go s = true → step s = PMF.pure none ∨
      ∃ (q : G.Walk s.1 s.2), q.IsSubwalk p ∧
        ∃ D : Round q S γ B κ ε η ξ, step s = D.law) :
    let m := Nat.clog 2 (n+1)
    miss (retryJump go step m (x,y)) (stopped go (truePair p) True) ≤
      chargeSlope B γ κ*(16/(15*L)) + m*chargeBase γ κ (ε+η) ξ := by
  have hA : 0 ≤ chargeSlope B γ κ := by unfold chargeSlope; positivity
  have hE : 0 ≤ chargeBase γ κ (ε+η) ξ := by unfold chargeBase; positivity
  have hu : Shrinks go step (spanSize G) (truePair p) True L (chargeSlope B γ κ)
      (chargeBase γ κ (ε+η) ξ) := by
    refine ⟨by linarith,hA,hE,active,?_⟩
    intro s hs ht
    rcases run s hs ht with h | ⟨q,hq,D,h⟩
    · rw [h,miss_pure (show progress (spanSize G) (truePair p) True s none from trivial)]
      have hsize : 0 < spanSize G s := by linarith [active s hs ht]
      positivity
    · rw [h]
      exact D.advances hp hR hB hq hg hk hb he
  exact hu.logarithmic n (x,y) ⟨p,⟨.nil,.nil,by simp⟩,hpos⟩
    (Nat.cast_le.mpr (hp.symm.trans_le hn)) hL

end PathPrinting.Electrical
