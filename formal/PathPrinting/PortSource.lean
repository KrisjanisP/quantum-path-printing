module

public import PathPrinting.PortMeasure
public import PathPrinting.PortMachine
public import PathPrinting.FrameAccess

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Spool
open Paid SimpleGraph Ten

variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V]
  {G D : SimpleGraph V} {c : V → ℕ} {a : Fetch V I} {s t : V} {l : List I}
  {R : Rules} {g n : ℕ} {β α : ℝ} {S : Socket G I} {r : Writer R g n G c I}

def stream (S : Socket G I) (c : V → ℕ) (s t : V) (a : Fetch V I) (R : Rules) (g n : ℕ) :=
  source G a s t (carrier G c S.feed R g n (2*(driver R g n).depth))

/-- Agreement of the shot recipe with the carrier as a law. The recipe
is existential and no assumption on its internal data representation
or implementation of the physical readout is made here. -/
structure Transmits (S : Socket G I) (c : V → ℕ) (s t : V) (a : Fetch V I)
    (r : Writer R g n G c I) : Prop where
  within : ∀ u m, (r u m).Within m
  tick : ∀ u m, (r u m).law = (stretch (exchange n) (stream S c s t a R g n u)).timeout m
  stopped : ∀ k m, Scribe.execute r k none (exchange n*m) =
    stretch (exchange n) ((stream S c s t a R g n).limited k none m)

theorem Executes.transmits (h : Executes R g n G c l s t a r) (hp : Public R g n β α)
    (ha : Numbering G a S.slot) (hl : ∀ i, i ∈ l) : Transmits S c s t a r := by
  have he : stream S c s t a R g n = root G c l s t a R g n :=
    carrier_source c R g n S.reads hl _ le_rfl ha s t
  refine ⟨h.implements.within,?_,?_⟩
  · rw [he]
    exact h.tick
  · intro k m
    rw [he,root,machine_source G c l hp,h.stopped]

theorem socket_attempt (hp : Public R g n β α) (c : V → ℕ) (d : ℕ) (hd : D ≤ G)
    (ha : Numbering D a S.slot) (hl : ∀ i, i ∈ l) (x y : V) (b m : ℕ) :
    (carrier G c S.feed R g n d).attempt D a x y b m =
      (baseline (driver R g n) G c l d).attempt D a x y b m := by
  rw [carrier_attempt c R g n S.reads hl d hd ha,machine_attempt G c l hp]

end PathPrinting.Electrical.Spool
