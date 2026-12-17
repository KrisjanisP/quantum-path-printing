module

public import PathPrinting.ArborDual
public import PathPrinting.ArborJointBill

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor
open Physical

variable {n a D r l K M : ℕ} {A T Z : Type} {s t : Fin n} {ha : a+22 ≤ digits n}
  {B : Adapter (Fin n) A (Nat.clog 2 D) r l}
  (R : Rig s t ha D) (d : Dirty s t ha D)
  (P : Selector.Pinout (digits n) B) (C : Chip (naming n) B T Z)
  (W : Word (digits n+Nat.clog 2 D) → Word r) (m : Scratch (digits n)) (hne : s ≠ t)

def wovenBill (i : Index s t ha D) : Columns :=
  let z := woven P C W m hne i
  ((((z.fee,z.extra,coin i,0),(job i).wordTicks),1),chalk R.engine d hne i)

/-- Use the reader's measured replies and its actual instruction counts.
The comparison to a shorter script is only used in the proof. -/
def assembled (g : Charged P C W m hne ha) (hk : K ≤ population n) (hm : M ≤ 2*(population n)^2) :
    Paid (Receipt n) :=
  R.console.replay (fun i => (woven P C W m hne i).sample (g i))
    (wovenBill R d P C W m hne) ((((0,0,0,1),0),0),0)
    (streamFuel (population n)) none (allowance ha hk hm)

theorem Event.retag_extra {X : Type} (x : Event n a X) (c : Reader.Counts) :
    (x.retag c).extra = x.extra := by cases x <;> rfl

variable [Fintype Z] (hc : C.Fits) (hD : D ≤ population n)
include hc hD

theorem wovenBill_align (i : Index s t ha D) :
    Align (spread n D l) (routedBill R d P W m hne i) (wovenBill R d P C W m hne i) := by
  obtain ⟨hl,he⟩ := woven_spec P C W m hne hc hD i
  refine ⟨hl,?_,rfl,rfl,rfl⟩
  simp only [wovenBill,routedBill,show (woven P C W m hne i).extra =
    (gated s t ha P W m hne i).extra from (congrArg Event.extra he).trans (Event.retag_extra _ _)]

theorem assembled_coupled (h : Energized P W m hne ha) (g : Charged P C W m hne ha)
    (hk : K ≤ population n) (hm : M ≤ 2*(population n)^2) :
    Coupled (spread n D l) (wired R d P W m hne h hk hm) (assembled R d P C W m hne g hk hm) := by
  rw [wired,assembled,funext (woven_sample P C W m hne hc hD h g)]
  exact R.console.couple _ _ _ _ (fun i _ => wovenBill_align R d P C W m hne hc hD i)
    _ _ _

end PathPrinting.Forest.Arbor
