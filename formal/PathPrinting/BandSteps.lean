module

public import PathPrinting.BandLoop
public import PathPrinting.BandFinal
public import PathPrinting.BandRecur

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph Flow GraphFlow Confidence BandTest

variable {V : Type} {G : SimpleGraph V} {x y a b : V} {p : G.Walk x y}
  {g : ℕ → ℝ} {w z : ℝ}

theorem Ordered.segment (h : Ordered p a b) :
    ∃ q : G.Walk a b, q.IsSubwalk p ∧ 0 < q.length := by
  obtain ⟨_,i,j,hij,hj,rfl,rfl⟩ := h
  obtain ⟨q,hq,hl⟩ := segment_exists p hij.le hj
  exact ⟨q,hq,by omega⟩

theorem Narrow.segment (h : Narrow p g z w a b) (hp : p.length = G.dist x y) :
    ∃ q : G.Walk a b, q.IsSubwalk p ∧ 0 < q.length ∧ (q.length:ℝ) ≤ 6*w ∧
      ∀ k ≤ p.length, |z-g k| ≤ w/8 →
        ∃ l < q.length, q.getVert l = p.getVert k ∧ q.getVert (l+1) = p.getVert (k+1) ∧
          3*w/4 ≤ (l:ℝ) ∧ 3*w/4 ≤ (q.length:ℝ)-l := by
  obtain ⟨_,i,j,hij,hj,rfl,rfl,hl,hh⟩ := h
  obtain ⟨q,hq,hlen⟩ := segment_exists p hij.le hj
  refine ⟨q,hq,by omega,by rwa [hlen,Nat.cast_sub hij.le],?_⟩
  intro k hk hz
  obtain ⟨hik,hkj,hs,_,ht,_⟩ := hh k hk hz
  have hv {l : ℕ} (hm : l ≤ q.length) := segment_vertex p hp hij.le hj q hq rfl rfl hm
  refine ⟨k-i,by omega,?_,?_,?_,?_⟩
  · rw [hv (by omega : k-i ≤ q.length),Nat.add_sub_of_le hik.le]
  · rw [hv (by omega : k-i+1 ≤ q.length),show i+(k-i+1) = k+1 by omega]
  · rwa [Nat.cast_sub hik.le]
  · rw [hlen,Nat.cast_sub hij.le,Nat.cast_sub hik.le]
    linarith

variable [Fintype V] {N : Net V G.edgeSet} {F : G.edgeSet → ℝ} {f : V → ℝ}

/-- Every true subinterval inherits the full deficit budget. -/
theorem inherit_loss (hor : IsOrientation G N) (hp : p.IsPath)
    (hF : Electric N x y F) (q : G.Walk a b) (hq : q.IsSubwalk p)
    {Q : G.edgeSet → ℝ} (hQ : Electric N a b Q) :
    (q.length:ℝ)-energy Q ≤ (p.length:ℝ)-energy F := by
  obtain ⟨f,hf⟩ := hF.2
  have h := deficit_le_walkLoss N hF f hf hQ q
  rw [walkLoss_eq] at h
  linarith [(subwalk_voltage_bounds N hor p hp hF f hf q hq).1]

variable {S : Type} {T : BandTest V S} {μ : PMF (Option G.edgeSet)} {γ ε η t hat : ℝ}

theorem Bracket.shortens (h : Bracket p N F f T μ w γ ε η)
    (hw : 64 ≤ w) (hs : w = t*hat/128) (ht : t ≤ 1) (hh : 0 < hat)
    (hr : |hat-energy F| ≤ w/8) (hn : Narrow p (voltage p f) z w a b) :
    ∃ q : G.Walk a b, q.IsSubwalk p ∧ 0 < q.length ∧
      16*(q.length:ℝ) ≤ energy F ∧ (q.length:ℝ) ≤ 6*w := by
  obtain ⟨q,hq,hpos,hl,_⟩ := hn.segment h.shortest
  have hmax := mul_le_of_le_one_left hh.le ht
  refine ⟨q,hq,hpos,?_,hl⟩
  linarith [(abs_le.mp hr).2]

end PathPrinting.Electrical
