module

public import PathPrinting.OrientRow

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Dial
open SimpleGraph GraphFlow Paid Forest

variable {V : Type} [Fintype V] {G D : SimpleGraph V} {x y : V}
  {p : D.Walk x y} {L n : ℕ} {T η ζ Z δ : ℝ} {C : Dial V} {R : Rules} {b : Batch}
  {a : Fin n → Option D.edgeSet} {z : Fin n → Judgement D}

/-- In particular, if an admitted occurrence was central, it survives
at the same index and its edge lies on an optimum. -/
theorem roster_of_kept (hp : p.length = D.dist x y) (ha : Admitted p R.q ζ a)
    (hk : ∀ i, Kept p R ζ (a i) (z i)) :
    Roster D x y R ζ (fun i => survives (z i)) := by
  constructor
  · intro i s hs
    change survives (z i) = some s at hs
    cases h : z i with
    | none => simp [h,survives] at hs
    | some t =>
      rcases t with ⟨t,_|_⟩
      · simp [h,survives] at hs
      · have : t = s := by simpa [h,survives] using hs
        subst t
        exact ((hk i).1 s true h).2.2 rfl
  · obtain ⟨i,e,hi,hc⟩ := ha.2
    obtain ⟨f,t,ht,hyes⟩ := (hk i).2 e hi
    exact ⟨i,(e,f),by simp [ht,hyes hc,survives],hc.safe hp⟩

def judgeRow (C : Dial V) (D : SimpleGraph V) (x y : V) (H : ℕ) (R : Rules)
    (d : Fin n → Option D.edgeSet) :=
  collect n (fun i => C.qualify D x y H R (d i))

namespace Installed
variable (h : C.Installed G p R L T) (hc : C.Configured p R L b δ)
include h hc

theorem qualify_meets (hL : 16*2^b.K ≤ L)
    (hres : ∀ q : D.Walk x y, q.length = D.dist x y → Locality.Resists q R.γ)
    (hZ : IsResistance D x y Z) (hgap : η*p.length < (p.length:ℝ)-Z)
    (hz : 2*ζ ≤ η) (ht : 192*(2:ℝ)^b.K*(5*C.P.θ) ≤ (η-ζ)*p.length)
    (d : Option D.edgeSet) (hn : ∀ e, d = some e → NearEdge D x y ζ e) :
    Meets (C.qualify D x y (2^b.K) R d) (Kept p R ζ d) (9*T) (9*C.P.η) := by
  have hr := h.clock.precision.risk
  have hT := h.clock.nonneg
  have hH := hc.positive.trans_le hc.main
  cases d with
  | none => exact ret_meets (by simp [Kept]) (by positivity) (by positivity)
  | some e =>
    have he := hn e rfl
    let u := (Search.net D).tail e
    let v := (Search.net D).head e
    rw [qualify,show 9*T = 7*T+2*T by ring,show 9*C.P.η = 7*C.P.η+2*C.P.η by ring]
    by_cases hs : OnOptimum D x y e
    · obtain ⟨q,hq,hem⟩ := hs
      have hlen := hq.trans h.shortest.symm
      have heq : e.val = s(u,v) := (Search.net_ok D e).symm
      have ha : D.Adj u v := by rw [← SimpleGraph.mem_edgeSet,← heq]; exact e.property
      have hnear : ResistanceGE (D.deleteEdges {e.val}) x y ((1-ζ)*q.length) := by
        rw [hq]; exact he
      rw [← hlen] at hgap ht
      apply (orient_meets h.clock h.sub hq heq ha hem (hlen.le.trans hc.main)
        hH hL h.signal hZ hgap hnear hz (by simpa using ht)).seq (by positivity)
      rintro j ⟨i,hi⟩
      exact h.screenEnd_meets hc hq (hres q hq) (s := (e,j)) he hi
    · apply (orient_cost h.clock h.sub hH e u v).seq (by positivity)
      intro j _
      exact h.screenEnd_other hc (s := (e,j)) he hs

theorem judge_meets (hL : 16*2^b.K ≤ L)
    (hres : ∀ q : D.Walk x y, q.length = D.dist x y → Locality.Resists q R.γ)
    (hZ : IsResistance D x y Z) (hgap : η*p.length < (p.length:ℝ)-Z)
    (hz : 2*ζ ≤ η) (ht : 192*(2:ℝ)^b.K*(5*C.P.θ) ≤ (η-ζ)*p.length)
    (ha : Admitted p R.q ζ a) :
    Meets (C.judgeRow D x y (2^b.K) R a)
      (fun z => ∀ i, Kept p R ζ (a i) (z i)) (n*(9*T)) (n*(9*C.P.η)) := by
  have := h.clock.precision.risk
  apply collect_meets (by positivity)
  intro i
  apply h.qualify_meets hc hL hres hZ hgap hz ht
  intro e he
  unfold NearEdge
  rw [← h.shortest]
  exact ha.1 i e he

end Installed
end PathPrinting.Electrical.Dial
