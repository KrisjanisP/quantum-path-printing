module

public import PathPrinting.ComponentIndex
public import PathPrinting.Contexts

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.CutPlan

variable {V : Type} [Fintype V] {G : SimpleGraph V} (Q : CutPlan G)
  (σ : Q.Seeds)

/-- Reuse the anchor geometry independently of the old last-clock
formula. Only the cap field of Search.Valid depends on that index. -/
theorem anchor_calibrated (hQ : Q.Valid) (hr : Q.rootOK σ) (hs : Q.Safe σ)
    (x : V) (hx : x ∈ Q.route.support) (i : ℕ) (hi : i ≤ Q.m)
    (A : Search (Q.graph σ x i))
    (hc : ∀ v, 1 ≤ A.c v) (hw : ∑ v, A.c v ≤ 2*(Fintype.card V)^2)
    (hports : ∀ v, ports G v ≤ A.c v) (hb : Q.H i ≤ A.H)
    (hk : A.K = componentIndex (Fintype.card V) A.b (∑ v, A.c v)) : A.Valid := by
  let B : Search (Q.graph σ x i) := {A with K := 5+A.b+Nat.clog 2 (Fintype.card V)}
  have h := Q.anchor_valid σ hQ hr hs x hx i hi B hc hw hports hb le_rfl
  apply A.valid_of_total h.acyclic hc h.enough h.diameter
  rw [hk]
  exact componentIndex_enough _ hw

end PathPrinting.Forest.CutPlan
