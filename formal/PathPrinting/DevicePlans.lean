module

public import PathPrinting.DirectionWidth
public import PathPrinting.PlanLaw
public import PathPrinting.FilterScene

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

open CutPlan Direction
variable {V A : Type} [Fintype V] {G : SimpleGraph V} {s t : V} {r L : ℕ}

/-- Every fixed call has a common row-level recipe before the deadline
is chosen. The table for the residual states may depend on the deadline. -/
def FixedCall (V : Type) [Fintype V] (p : Paid A) (u : ℕ) (P : Pricing := WalkDraw V) :=
  ∃ t : Recipe P A, t.law = p ∧
    ∀ m, m < 2^(400*u) → t.LocalPlan p m (910*u)

theorem FixedCall.send {p : Paid A} {u : ℕ} {P : Pricing} (h : FixedCall V p u P)
    {B : Type} (g : A → B) : FixedCall V (p.send g) u P := by
  obtain ⟨t,ht,hs⟩ := h
  exact ⟨t.rename g,by rw [Recipe.rename_law,ht],fun m hm => (hs m hm).send g⟩

theorem Search.ScanWindow.fixed {Q : Search G} {δ : ℝ} {u : ℕ}
    [MeasurableSpace (Option G.edgeSet)] [MeasurableSingletonClass (Option G.edgeSet)]
    (h : Q.ScanWindow δ r L u) (x y : V) :
    FixedCall V (Q.firstCall δ x y) u :=
  ⟨_,Q.directFirst_law δ x y,fun _ hm => h.first hm x y⟩

namespace CutPlan.Meter
variable {Q : CutPlan G} (D : Meter Q r L)

def Windows (u : ℕ) :=
  ∀ i K x P, (D.device i K x P).ScanWindow D.δ r L u

abbrev unrestricted (_ : ℕ) (_ : SimpleGraph V) (_ : Sym2 V → Bool) := Unit

structure LocalCalls (u : ℕ) (P : Pricing := WalkDraw V)
    (scope : ℕ → SimpleGraph V → (Sym2 V → Bool) → Type := Q.Scene D.σ) : Prop where
  edge : ∀ i K x pred a b, scope i K pred → FixedCall V (D.edge i K x pred a b) u P
  estimate : ∀ i K x, scope i K (fun _ => false) → FixedCall V (D.estimate i K x) u P
  read : ∀ i K x a, scope i K (fun _ => false) → FixedCall V (D.read i K x a) u P
  tag : ∀ i K x y z U C, scope i K (fun _ => false) → FixedCall V (D.tag i K x y z U C) u P

theorem LocalCalls.restrict {D : Meter Q r L} {u : ℕ} {P : Pricing}
    (h : D.LocalCalls u P unrestricted) : D.LocalCalls u P :=
  ⟨fun i K x pred a b _ => h.edge i K x pred a b (),
   fun i K x _ => h.estimate i K x (),
   fun i K x a _ => h.read i K x a (),
   fun i K x y z U B _ => h.tag i K x y z U B ()⟩

theorem local_calls {u : ℕ} (h : D.Windows u) : D.LocalCalls u (WalkDraw V) unrestricted := by
  constructor
  · intro i K x P a b _
    let _ : MeasurableSpace (Option K.edgeSet) := ⊤
    simp only [edge]
    apply FixedCall.send
    exact (h i K x P).fixed a b
  · intro i K x _
    let _ : MeasurableSpace (Option K.edgeSet) := ⊤
    simp only [estimate]
    apply FixedCall.send
    exact (h i K x (fun _ => false)).fixed x x
  · intro i K x a _
    rw [read]
    let A := D.device i K x (fun _ => false)
    exact ⟨_,A.directRead_law D.δ D.f D.τ a,fun _ hm =>
      (h i K x (fun _ => false)).lookup hm D.f D.τ a⟩
  · intro i K x y z U B _
    rw [tag]
    let A := D.device i K x (fun _ => false)
    exact ⟨_,A.directCode_law D.δ D.f D.τ y z U B,fun _ hm =>
      (h i K x (fun _ => false)).encode hm D.f D.τ y z U B⟩

end CutPlan.Meter

/-- All four device calls, for arbitrary seeds, levels and filtered
graphs. This applies also to erroneous states in rehearsal or printing. -/
theorem device_plans (p : G.Walk s t) (T a : ℕ) (hT : T ≤ 8*Fintype.card V)
    (hn : 2 ≤ Fintype.card V) (ha : a+20 ≤ Nat.clog 2 (Fintype.card V))
    (D : Meter (scheme p T (a+3)) (width (Fintype.card V))
      (SeedWalk.trials (confidence (Fintype.card V) (a+3))))
    (hδ : D.δ = 1/(Fintype.card V:ℝ)^(a+128)) :
    D.LocalCalls (Nat.clog 2 (Fintype.card V)) (WalkDraw V) Meter.unrestricted :=
  D.local_calls (device_window p T a hT hn ha D hδ)

end PathPrinting.Forest
