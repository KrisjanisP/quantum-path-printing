module

public import PathPrinting.ComponentBounds
public import PathPrinting.WalkPulse
public import PathPrinting.TaskShape

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

open SimpleGraph Terminal Schedule
open scoped GraphFlow
variable {V : Type} [Fintype V] {G : SimpleGraph V} {s t : V}

/-- Single-stage addresses, indexed by the saved scale, answer type,
distribution and exact price. Only the addressed label task is needed.
`a` is the exponent used for the hierarchy itself. -/
inductive ClockReading (p : G.Walk s t) (a : ℕ) (c : V → ℕ) :
    Option ℕ → (X : Type) → PMF X → ℕ → Type where
  | scale (i : Scales (Fintype.card V)) (j : Index (terminalIndex (Fintype.card V))) :
    ClockReading p a c none Bool
      (binaryPMF (sample G s t c (dyadic i) _ j)
        ((terminalLayout G s t c (dyadic i)).probeP_mem _ 10 _ j))
      (steps (tick j.1) 10)
  | root (T : ℕ) (σ : (scheme p T a).Seeds) (j : Index (terminalIndex (Fintype.card V)))
      (source : (scheme p T a).RootSource σ T) :
    ClockReading p a c (some T) Bool
      (binaryPMF (sample (G.deleteEdges ((scheme p T a).cuts σ 0 ∅)) s t c T _ j)
        ((terminalLayout (G.deleteEdges ((scheme p T a).cuts σ 0 ∅)) s t c T).probeP_mem _ 10 _ j))
      (steps (tick j.1) 10)
  | test {T : ℕ} {F : SimpleGraph V} {A : Search F}
      (l : Site (scheme p T a) c A) (i : A.Test) :
    ClockReading p a c (some T) Bool (binaryPMF (A.mean i) (A.mean_range i)) (A.testSteps i)
  | label {T : ℕ} {F : SimpleGraph V} {A : Search F}
      (l : Site (scheme p T a) c A) (q : LabelTask V (Direction.width (Fintype.card V)))
      (i : MemberIndex A.K (Direction.width (Fintype.card V)))
      (shape : A.TaskShape (vertexLabels V) q) :
    ClockReading p a c (some T) Bool
      (binaryPMF (A.labelMean (fun _ : Unit => q) ((),i)) (A.label_range _ _))
      (A.slotPrice 1 i)
  | edge {T : ℕ} {F : SimpleGraph V} {A : Search F}
      (l : Site (scheme p T a) c A) (i : A.Row) :
    ClockReading p a c (some T) (Option F.edgeSet) (A.pmf i) (steps (longClock i.1) 17)

def clockPrice (p : G.Walk s t) (a : ℕ) (c : V → ℕ) (T : Option ℕ) : Pricing :=
  fun X μ w => Nonempty (ClockReading p a c T X μ w)

namespace ClockReading
variable {p : G.Walk s t} {a w M : ℕ} {c : V → ℕ} {T : Option ℕ} {X : Type} {μ : PMF X}

theorem pulse (z : ClockReading p a c T X μ w) : Pulse V X μ w := by
  cases z with
  | scale i j => exact .probe G s t c (dyadic i) _ j
  | root T σ j _ => exact .probe (G.deleteEdges ((scheme p T a).cuts σ 0 ∅)) s t c T _ j
  | @test _ F A l i => exact .test A i
  | @label _ F A l q i _ => exact .label A (fun _ : Unit => q) ((),i)
  | @edge _ F A l i => exact .edge A i

def clock : ClockReading p a c T X μ w → ℕ
  | .scale _ j | .root _ _ j _ => tick j.1
  | .test (A := A) _ i => A.testClock i
  | .label (A := A) _ _ i _ => A.memberClock i
  | .edge _ i => longClock i.1

/-- A component address names a level of exactly the stored hierarchy.
Terminal probes are a separate family with their own full-mode cap. -/
def level : ClockReading p a c T X μ w → Option (Fin ((scheme p (T.getD 0) a).m+1))
  | .scale .. | .root .. => none
  | .test l _ | .label l _ _ _ | .edge l _ => some l.level

def ceiling (z : ClockReading p a c T X μ w) (M : ℕ) :=
  match z.level with
  | none => terminalLimit (Fintype.card V)
  | some i => componentLimit ((scheme p (T.getD 0) a).H i) M

theorem bound (z : ClockReading p a c T X μ w)
    (hu : 0 < ∑ v, c v) (hm : ∑ v, c v ≤ M) : (z.clock : ℝ) ≤ z.ceiling M := by
  have hn := Fintype.card_pos_iff.mpr (show Nonempty V from ⟨s⟩)
  cases z with
  | scale i j => exact terminalIndex_bound hn j
  | root T σ j _ => exact terminalIndex_bound hn j
  | test l i => exact (l.clocks (scheme_height_pos _ _ _ _) hu hm).1 i
  | label l q i _ => exact (l.clocks (scheme_height_pos _ _ _ _) hu hm).2.1 _ i
  | edge l i => exact (l.clocks (scheme_height_pos _ _ _ _) hu hm).2.2 i

theorem charge (z : ClockReading p a c T X μ w) :
    2 ≤ z.clock ∧ ∃ b : ℕ, (b = 10 ∨ b = 11 ∨ b = 17) ∧ w = steps z.clock b := by
  cases z with
  | scale i j => exact ⟨tick_ge _,10,.inl rfl,rfl⟩
  | root T σ j _ => exact ⟨tick_ge _,10,.inl rfl,rfl⟩
  | @test _ F A l i =>
    obtain ⟨b,hb,he⟩ := A.testClock_steps i
    exact ⟨A.testClock_ge i,b,.inr hb,he⟩
  | @label _ F A l q i _ =>
    exact ⟨A.memberClock_ge i,11,.inr (.inl rfl),(A.memberClock_steps i 1).trans (one_mul _)⟩
  | @edge _ F A l i => exact ⟨A.rowClock_ge i,17,.inr (.inr rfl),rfl⟩

end ClockReading
end PathPrinting.Forest
