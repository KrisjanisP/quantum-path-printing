module

public import PathPrinting.StopScale

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

open SimpleGraph Hash Terminal
variable {V : Type} [Fintype V] {G : SimpleGraph V} {s t : V} {K M : ℕ}

/-- The scale-good event already excludes rejection. Use that event
before composing with the suffix, without charging another error. -/
theorem stopped_power (hG : G.IsAcyclic) (hr : G.Reachable s t) (hne : s ≠ t)
    (c : V → ℕ) (hc : ∀ v, 1 ≤ c v) (hp : ∀ v, ports G v ≤ c v)
    (hw : ∑ v, c v ≤ 2*(Fintype.card V)^2)
    (a : ℕ) (ha : a+22 ≤ Nat.clog 2 (Fintype.card V))
    (hk : G.dist s t ≤ K) (hm : volume G s c ≤ M) :
    let n := Fintype.card V
    Paid.Meets (stopped hr a c K M) (Printed G s t)
      (powerRate n * Real.sqrt ((G.dist s t:ℝ)*volume G s c)) (1/(n:ℝ)^a) := by
  intro n
  have hn : 0 < Nat.clog 2 (Fintype.card V) := by omega
  obtain ⟨p,hd⟩ := hr.exists_walk_length_eq_dist
  have hpath := p.isPath_of_length_eq_dist hd
  apply printed_of_completed
  apply cutoff_shortest p hpath hd hk hm
  simp only [streamStep,dite_eq_left hn]
  rw [stop_completed _ _ _ _ _ _ _ ha]
  apply after_scale hG p hpath hne c hc hp hw a ha
  intro T ht hl hu
  rw [ite_eq_right (by omega : ¬ 8*K < T),live_independent p (Classical.choice hr)]
  exact liveScale_good hG p hpath hne T (a+2) ht hl hu (by omega) c hc hp hw _ _ _

end PathPrinting.Forest
