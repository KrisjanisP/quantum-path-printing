module

public import PathPrinting.ArborPairBill

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor

variable {n a D l K M : ℕ} {s t : Fin n} {ha : a+22 ≤ digits n}
  {G : SimpleGraph (Fin n)} {hr : G.Reachable s t}

structure Detailed (hr : G.Reachable s t) (ha : a+22 ≤ digits n) (D l K M : ℕ)
    (price : ℕ → ℝ) (cap δ : ℝ) (p : Paid (Receipt n)) (m : ℕ := spread n D l) : Prop where
  law : p.send Prod.fst = streamProgram hr a (seats n D) K M
  support : ∀ y ∈ p.support,
    y.2 ≤ deadline (population n) K M ∧ Retained hr ha D K M (y.1.report.journal,y.2) ∧
    (y.2:ℝ) ≤ cap+1 ∧ y.1.Detailed a D l (cap+1) m ∧
    y.1.2.2 ≤ 2420000000*(digits n)^5*y.2 ∧
    y.1.report.2.2 ≤ 4*y.2 + 5*attempts (population n) (a+2)+2
  success : G.dist s t ≤ K →
    p.Meets (fun z => Printed G s t z.1 ∧ z.Detailed a D l (price (G.dist s t)) m)
      (price (G.dist s t)) δ

/-- Project the same joint observation twice. No independence of fees
from the printed word, the stopping time or the failure event is needed. -/
theorem Routed.detail_at {m : ℕ} {p q : Paid (Receipt n)} {price : ℕ → ℝ} {cap δ : ℝ}
    (v : Routed hr ha D l K M price cap δ p) (hm : 1 ≤ m) (h : Coupled m p q) :
    Detailed hr ha D l K M price cap δ q m := by
  obtain ⟨z,rfl,rfl,hz⟩ := h
  refine ⟨?_,?_,?_⟩
  · have hl := v.law
    rw [Paid.send_send] at hl ⊢
    exact hl
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
    have hp : (x.1.left,x.2) ∈ (z.send Twin.left).support :=
      (PMF.mem_support_map_iff _ _ _).mpr ⟨x,hx,rfl⟩
    obtain ⟨hw,hr',ht,hp',h₁,h₂⟩ := v.support _ hp
    have e := hz x hx
    refine ⟨hw,hr',ht,e.detail_at hm hp',?_,?_⟩
    · exact e.writes.le.trans h₁
    · exact e.requests.le.trans h₂
  · intro hk
    have he := v.success hk
    rw [Paid.meets_send_iff] at he ⊢
    refine le_trans (Confidence.miss_support ?_) he
    rintro y hy ⟨⟨hp,hb⟩,ht⟩
    exact ⟨⟨hp,(hz y hy).detail_at hm hb⟩,ht⟩

theorem Routed.detail {p q : Paid (Receipt n)} {price : ℕ → ℝ} {cap δ : ℝ}
    (v : Routed hr ha D l K M price cap δ p) (h : Coupled (spread n D l) p q) :
    Detailed hr ha D l K M price cap δ q :=
  v.detail_at (spread_pos n D l) h

end PathPrinting.Forest.Arbor
