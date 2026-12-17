module

public import PathPrinting.BlindPass
public import PathPrinting.MeasuredForest

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

open SimpleGraph Hash SeedWalk CutPlan Terminal
variable {V A : Type} [Fintype V] {G : SimpleGraph V} {s t : V} {Q : CutPlan G}
  {k r L : ℕ}

namespace CutPlan.Meter

variable (D : Meter Q r L) (q : G.Walk Q.source Q.target)

theorem reindex_sweep (T a : ℕ) (σ : Fin k → Q.Seeds) (τ : Fin k → Fin L → Seed r)
    (live : Fin k → Bool) :
    (D.reindex q).sweep T a σ τ live = D.sweep T a σ τ live := by
  have hr (i : Fin k) (b : Bool) :
      ((D.reindex q).reload (σ i) (τ i)).run T a b = (D.reload (σ i) (τ i)).run T a b :=
    (D.reload (σ i) (τ i)).reindex_run q T a b
  simp only [sweep,emit,hr]
  rfl

theorem reindex_word [Fintype A] [Nonempty A] (cut : A → Q.Seeds) (tag : A → Fin L → Seed r)
    (k T a K M : ℕ) (δ : ℝ) :
    (D.reindex q).word cut tag k T a K M δ = D.word cut tag k T a K M δ := by
  unfold word
  congr 1
  funext w
  have hr : rootCall (Q.reindex q) (fun i => cut (w i)) (D.reindex q).c T K M δ =
      rootCall Q (fun i => cut (w i)) D.c T K M δ := rfl
  rw [hr]
  congr 1
  funext live
  exact D.reindex_sweep q _ _ _ _ _

end CutPlan.Meter

theorem atScale_independent (p q : G.Walk s t) (T a : ℕ) (c : V → ℕ)
    (f : V ↪ Bits (Direction.width (Fintype.card V)))
    (e : CutPacking (Fintype.card V)) (g : TagPacking (Fintype.card V)) :
    atScale q T a c f e g = atScale p T a c f e g := by
  let n := Fintype.card V
  let Q := scheme p T (a+3)
  let Ω := Q.CutTape × DirectionTape n (a+3)
  exact (controller p T a c f).reindex_word q (fun u : Ω => seeds e u.1)
    (fun u => seeds g u.2) (attempts n a) T (a+3) n (2*n^2) (1/(n:ℝ)^a)

/-- No acyclicity, length, or simplicity hypothesis. Even the joint
distribution with cost is invariant under every change of witness. -/
theorem measured_independent (p q : G.Walk s t) (a : ℕ) (c : V → ℕ)
    (f : V ↪ Bits (Direction.width (Fintype.card V)))
    (e : CutPacking (Fintype.card V)) (g : TagPacking (Fintype.card V)) :
    measured q a c f e g = measured p a c f e g := by
  simp only [measured,atScale_independent p q]

/-- Take a proof of the connectivity promise. Any representative of
that proposition can fill the unused walk field in the proof model. -/
def forestLaw (hr : G.Reachable s t) (a : ℕ) (c : V → ℕ)
    (f : V ↪ Bits (Direction.width (Fintype.card V)))
    (e : CutPacking (Fintype.card V)) (g : TagPacking (Fintype.card V)) : Paid (List V) :=
  measured (Classical.choice hr) a c f e g

theorem forestLaw_good (hG : G.IsAcyclic) (hr : G.Reachable s t) (hne : s ≠ t)
    (c : V → ℕ) (hc : ∀ v, 1 ≤ c v) (hports : ∀ v, ports G v ≤ c v)
    (hw : ∑ v, c v ≤ 2*(Fintype.card V)^2)
    (a : ℕ) (ha : a+22 ≤ Nat.clog 2 (Fintype.card V))
    (f : V ↪ Bits (Direction.width (Fintype.card V)))
    (e : CutPacking (Fintype.card V)) (g : TagPacking (Fintype.card V))
    (p : G.Walk s t) (hp : p.IsPath) :
    let n := Fintype.card V
    Paid.Meets (forestLaw hr a c f e g) (· = p.support)
      (powerRate n * Real.sqrt ((p.length:ℝ)*volume G s c)) (1/(n:ℝ)^a) := by
  rw [forestLaw,measured_independent p]
  exact measured_good hG p hp hne c hc hports hw a ha f e g

end PathPrinting.Forest
