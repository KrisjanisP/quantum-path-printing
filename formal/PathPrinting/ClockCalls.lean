module

public import PathPrinting.ClockMenu

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

open SimpleGraph CutPlan Direction Hash
open scoped GraphFlow
variable {V : Type} [Fintype V] {G F : SimpleGraph V} {s t : V} {a T u L : ℕ}
  {p : G.Walk s t} {c : V → ℕ} {A : Search F} {δ : ℝ}

theorem FixedCall.reprice {P U : Pricing} {X : Type} {q : Paid X} {r : Recipe U X}
    (h : r.Permits P) (hl : r.law = q)
    (hw : ∀ m, m < 2^(400*u) → r.LocalPlan q m (910*u)) : FixedCall V q u P := by
  subst q
  exact Recipe.lift_pricing h hw

namespace Site
variable (l : Site (scheme p T a) c A) (h : A.ScanWindow δ (width (Fintype.card V)) L u)

include l h

theorem first [MeasurableSpace (Option F.edgeSet)] [MeasurableSingletonClass (Option F.edgeSet)]
    (x y : V) : FixedCall V (A.firstCall δ x y) u (clockRows p a c (some T)) := by
  refine FixedCall.reprice ?_ (A.directFirst_law δ x y) (fun _ hm => h.first hm x y)
  exact Dialogue.direct_permits _ _ _ _ _ (l.edge_menu _ _)

theorem lookup (f : V ↪ Bits (width (Fintype.card V))) (hf : f = vertexLabels V)
    (τ : Fin L → Seed (width (Fintype.card V))) (b : Code (width (Fintype.card V)) L) :
    FixedCall V (A.readCall δ f τ b) u (clockRows p a c (some T)) := by
  subst f
  refine FixedCall.reprice ?_ (A.directRead_law δ _ τ b) (fun _ hm => h.lookup hm _ τ b)
  exact Dialogue.paying_permits _ _ _ _ (l.label_menu _ _ (A.lookupShape _ τ b))

theorem encode (f : V ↪ Bits (width (Fintype.card V))) (hf : f = vertexLabels V)
    (τ : Fin L → Seed (width (Fintype.card V))) (x y : V) (U B : ℕ) :
    FixedCall V (A.codeCall δ f τ x y U B) u (clockRows p a c (some T)) := by
  subst f
  refine FixedCall.reprice ?_ (A.directCode_law δ _ τ x y U B) (fun _ hm => h.encode hm _ τ x y U B)
  exact Dialogue.paying_permits _ _ _ _ (l.label_menu _ _ (A.tagShape _ x y τ _))

end Site

/-- The clock address is supplied at the source of the request, before
pooling states across branches or incoming balances. -/
theorem CutPlan.Meter.clock_calls (D : Meter (scheme p T a) (width (Fintype.card V)) L)
    (hs : (scheme p T a).Source D.σ) (hf : D.f = vertexLabels V) (h : D.Windows u) :
    D.LocalCalls u (clockRows p a D.c (some T)) := by
  constructor
  · intro i K x P y z hK
    let _ : MeasurableSpace (Option K.edgeSet) := ⊤
    exact ((D.site i K x P hs hK).first (h i K x P) y z).send (fun w => w.bind Prod.snd)
  · intro i K x hK
    let _ : MeasurableSpace (Option K.edgeSet) := ⊤
    unfold estimate
    exact ((D.site i K x (fun _ => false) hs hK).first (h i K x _) x x).send _
  · intro i K x b hK
    exact (D.site i K x (fun _ => false) hs hK).lookup (h i K x _) D.f hf D.τ b
  · intro i K x y z U B hK
    exact (D.site i K x (fun _ => false) hs hK).encode (h i K x _) D.f hf D.τ y z U B

end PathPrinting.Forest
