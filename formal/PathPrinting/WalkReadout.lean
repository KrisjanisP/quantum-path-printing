module

public import PathPrinting.Born
public import PathPrinting.FullState
public import PathPrinting.ClockReading

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

open Slots Schedule
open scoped GraphFlow

/-- Parameters of a single walk experiment. They specify the actual
layout and initial amplitudes, independently of the reply distribution. -/
structure WalkReadout (V X : Type) [Fintype V] where
  G : SimpleGraph V
  c : V → ℕ
  h : ℕ
  A : Type
  [finitePins : Fintype A]
  pin : A → V
  α : ℝ
  s : A → ℝ
  target : Set V
  prec : ℕ
  tag : Idx A G.edgeSet (Layout.Spare (Search.net G) pin c h) → X
  null : X

attribute [instance] WalkReadout.finitePins

namespace WalkReadout
variable {V X : Type} [Fintype V] (L : WalkReadout V X) (J : ℕ)

abbrev Spares := Layout.Spare (Search.net L.G) L.pin L.c L.h
abbrev Slot := Idx L.A L.G.edgeSet L.Spares
abbrev Aux := Ancillas (precisionBits J L.prec) (precisionStages J L.prec)
abbrev Basis := L.Aux J × L.Slot

def layout := Layout.layout (Search.net L.G) L.pin L.c L.h

def state : L.Aux J → EuclideanSpace ℝ L.Slot :=
  L.layout.fullState (precisionBits J L.prec) (precisionStages J L.prec) L.h L.α
    (1-1/J) L.target L.s

def read : L.Basis J → X :=
  onBlank (zeroAncillas _ _) L.tag L.null

def Realizes (μ : PMF X) (w : ℕ) : Prop :=
  (∑ r, ‖L.state J r‖^2) = 1 ∧ Born (L.state J) (L.read J) μ ∧ w = steps J L.prec

theorem Realizes.price {L : WalkReadout V X} {J w : ℕ} {μ : PMF X}
    (h : L.Realizes J μ w) : w = 2^(precisionStages J L.prec)-1 :=
  h.2.2.trans (Comparison.walk_steps _)

def single (G : SimpleGraph V) (x : V) (c : V → ℕ) (h : ℕ) (T : Set V) :
    WalkReadout V Bool :=
  ⟨G,c,h,Unit,fun _ => x,1,fun _ => 1,T,11,fun _ => true,false⟩

def pair (G : SimpleGraph V) (x y : V) (c : V → ℕ) (h : ℕ) (s : ℝ) (a : ℕ) :
    WalkReadout V Bool :=
  ⟨G,c,h,Bool,fun i => if i then x else y,Slots.scale,signs s,
    ∅,a,fun _ => true,false⟩

def edge (G : SimpleGraph V) (x y : V) (c : V → ℕ) (h : ℕ) :
    WalkReadout V (Option G.edgeSet) :=
  ⟨G,c,h,Bool,fun i => if i then x else y,Slots.scale,signs (-1),
    ∅,17,edgeTag _ _ _,none⟩

theorem single_law (G : SimpleGraph V) (x : V) (c : V → ℕ) (h : ℕ) (T : Set V)
    (hp : ‖(single G x c h T).state J (zeroAncillas _ _)‖^2 ∈ Set.Icc (0:ℝ) 1) :
    (single G x c h T).Realizes J (binaryPMF _ hp) (steps J 11) := by
  have hv : (∑ r, ‖(single G x c h T).state J r‖^2) = 1 :=
    Layout.fullState_one (single G x c h T).layout (precisionBits J 11)
      (precisionStages J 11) h (1-1/J) T
  exact ⟨hv,Born.binary _ _ hv hp,rfl⟩

theorem pair_law (G : SimpleGraph V) (x y : V) (c : V → ℕ) (h : ℕ)
    (s : ℝ) (a : ℕ) (hs : s = 1 ∨ s = -1)
    (hp : ‖(pair G x y c h s a).state J (zeroAncillas _ _)‖^2 ∈ Set.Icc (0:ℝ) 1) :
    (pair G x y c h s a).Realizes J (binaryPMF _ hp) (steps J a) := by
  have hv : (∑ r, ‖(pair G x y c h s a).state J r‖^2) = 1 :=
    Layout.fullState_two (pair G x y c h s a).layout (precisionBits J a)
      (precisionStages J a) h (1-1/J) s hs
  exact ⟨hv,Born.binary _ _ hv hp,rfl⟩

theorem edge_law (G : SimpleGraph V) (x y : V) (c : V → ℕ) (h : ℕ)
    (hw : ‖(edge G x y c h).state J (zeroAncillas _ _)‖ ≤ 1) :
    (edge G x y c h).Realizes J
      (Events.draw (edge G x y c h).tag _ hw) (steps J 17) := by
  have hv : (∑ r, ‖(edge G x y c h).state J r‖^2) = 1 :=
    Layout.fullState_two (edge G x y c h).layout (precisionBits J 17)
      (precisionStages J 17) h (1-1/J) (-1) (Or.inr rfl)
  exact ⟨hv,Born.draw _ _ hv _ hw,rfl⟩

end WalkReadout
end PathPrinting.Forest
