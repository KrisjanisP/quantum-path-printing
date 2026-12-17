module

public import PathPrinting.OuterJudge

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Outer
open Kruskal Electrical SimpleGraph Locality Balls Paid Inspection Portal Thin.Grid

variable {n w b : ℕ} [NeZero n] {d : Fin n → ℕ} {G : SimpleGraph (Fin n)}

/-- One implementation for every choice of pins, distance cap and
capacity budget. Only termination and spending are unconditional. -/
structure Service (z : Menu n w b) (code : Writer n w b d G) : Prop where
  installed : (z.engine (equipment n w b) d G).Installed code
  start : ∀ s t, Live z (equipment n w b) d G (.start (levels w b) s t)
  next : ∀ t t' v m j, Live z (equipment n w b) d G t →
    (some (.inr (v,t')),j) ∈ (code t m).law.support → Live z (equipment n w b) d G t'
  space : ∀ (K : ℕ) (M : ℝ), K ≤ n → M ≤ (2:ℝ)^b →
    Finite (Saved z d G K M) ∧ Nat.card (Saved z d G K M) ≤ 2^(2500*(w+1)*bits b^2)
  hard : ∀ s t K M, Bound (run code s t K M) (deadline w b K M)
  delivers : ∀ s t K M, Capacity G d → Bounded (core G s t) w → s ≠ t → G.Reachable s t →
    G.dist s t ≤ K → mass G s d ≤ M → M ≤ (2:ℝ)^b →
    Meets (run code s t K M) (Forest.Printed G s t)
      (bill w b (G.dist s t) (mass G s d)) (1/(2:ℝ)^b)

theorem Menu.service (z : Menu n w b) (h : Sufficient n w b)
    (d : Fin n → ℕ) (G : SimpleGraph (Fin n)) :
    ∃ code : Writer n w b d G, Service z code := by
  obtain ⟨code,hi⟩ := z.install d G h.rules.pins h.rules.rank
  exact ⟨code,hi,live_start z _ d G,fun _ _ _ _ _ => live_next hi,
    fun _ _ => z.saved d G h.rules.pins h.rules.rank,fun _ _ _ _ => hi.bound _ _ _ _ _,
    fun _ _ _ _ => h.success hi⟩

end PathPrinting.Blocks.Outer
