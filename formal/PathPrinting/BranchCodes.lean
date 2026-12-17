module

public import PathPrinting.CallTable

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.CutPlan

open SimpleGraph Hash Direction
variable {V : Type} [Fintype V] {G : SimpleGraph V} {Q : CutPlan G}
  {σ : Q.Seeds} {r L : ℕ} {f : V ↪ Bits r} {c : V → ℕ} {τ : Fin L → Seed r}
  {x z : V} {s : Stack r L}

/-- The first code in the top-first scan can be read in its own strict
checkpoint. Both filters are indexed at the current, possibly moved, pin. -/
def Held (σ : Q.Seeds) (f : V ↪ Bits r) (c : V → ℕ) (τ : Fin L → Seed r)
    (x : V) (s : Stack r L) : Prop :=
  ∀ j a, saved s = some (j,a) → j ≤ latest s ∧
    ∃ e, Decision f c τ G (Q.graph σ x j) (Q.graph σ x (latest s)) x Q.target e (some a)

theorem held_nil : Held σ f c τ x [] := by simp [Held,saved]

theorem Held.move (h : Held σ f c τ x s)
    (hz : (Q.graph σ x (latest s)).Reachable x z) : Held σ f c τ z s := by
  intro j a he
  obtain ⟨hj,e,hd⟩ := h j a he
  have hr := hz.mono (Q.graph_anti σ x hj)
  refine ⟨hj,e,?_⟩
  rw [← Q.graph_eq σ _ hr, ← Q.graph_eq σ _ hz, Decision,
    ← region_congr f c hr, ← zone_congr hz]
  exact ⟨hd.1.move hz,hd.2⟩

theorem Held.push (h : Held σ f c τ x s) (rem : ℕ) (t : Option (Code r L))
    (hd : ∀ a, t = some a → ∃ e,
      Decision f c τ G (Q.graph σ x (latest s)) (Q.graph σ x s.length) x Q.target e (some a))
    (hz : (Q.graph σ x s.length).Reachable x z) :
    Held σ f c τ z (⟨rem,t⟩ :: s) := by
  cases t with
  | none => exact h.move (hz.mono (Q.graph_anti σ x (latest_le s)))
  | some a =>
    apply Held.move (x := x) _ hz
    intro j b he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj he)
    exact ⟨latest_le s,hd a rfl⟩

end PathPrinting.Forest.CutPlan
