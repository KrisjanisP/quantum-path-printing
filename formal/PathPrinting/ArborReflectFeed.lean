module

public import PathPrinting.ArborImprint
public import PathPrinting.ArborProtectedSuite

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor
open Physical

variable {n a D r l K M j : ℕ} {A T Z : Type} {s t : Fin n} {ha : a+22 ≤ digits n}
  {B : Adapter (Fin n) A (Nat.clog 2 D) r l}
  {P : Selector.Pinout (digits n) B} {C : Chip (naming n) B T Z}
  (L : Ingress.Leads P C) (W : Word (digits n+Nat.clog 2 D) → Word r)
  (m : Scratch (digits n)) (hne : s ≠ t)

namespace Feed

/-- Supply the live operations only. Unused addresses have the same default
in every refinement, including off the support of the reply law. -/
abbrev Live (n a : ℕ) := {X : Type} → (o : Order n a X) → o.Ready → Event n a X

def install (ha : a+22 ≤ digits n) (run : Live n a) : Feed s t ha D := fun i =>
  if h : opOK i then run (job i) (order_sound s t _ D ⊥ hne ha i h).ready
    else (job i).unused

theorem install_sim (hj : 1 ≤ j) (run : Live n a)
    (ok : ∀ {X : Type} (o : Order n a X) (h : o.Ready),
      let x := o.route s ha P W m h
      let y := run o h
      Reader.Within j x.fee y.fee ∧ y = x.retag y.fee) :
    Sim j (gated s t ha P W m hne) (install hne ha run) := by
  intro i
  unfold install gated
  by_cases hi : opOK i
  · rw [dite_eq_left hi,dite_eq_left hi]
    exact ok _ _
  · rw [dite_eq_right hi,dite_eq_right hi]
    exact ⟨⟨rfl,Nat.le_mul_of_pos_left _ hj⟩,(Event.retag_self _).symm⟩

end Feed

def reflected (ha : a+22 ≤ digits n) : Feed s t ha D :=
  Feed.install hne ha (Order.reflectRead L W m s ha)

theorem turnFactor_le (ha : a+22 ≤ digits n) (hD : D ≤ population n) (r l : ℕ) :
    turnFactor n a D r l ≤ (40*(l+1)+420)*digits n + 240*(a+22)*(digits n)^3 +
      (3200*(digits n)^2 + 8*(r*(l+1))) :=
  Nat.add_le_add_right (gain_le ha hD l) _

variable [Fintype Z] (hc : C.Fits) (hD : D ≤ population n)
include hc hD

theorem reflected_sim (ha : a+22 ≤ digits n) :
    Feed.Sim (turnFactor n a D r l) (gated s t ha P W m hne) (reflected L W m hne ha) :=
  Feed.install_sim W m hne (turnFactor_pos _ _ _ _ _)
    (Order.reflectRead L W m s ha) (Order.reflectRead_spec L W m hc hD s ha)

theorem reflected_coupled (R : Rig s t ha D) (d : Dirty s t ha D)
    (h : Energized P W m hne ha) (g : Feed.Normal (reflected L W m hne ha))
    (hk : K ≤ population n) (hm : M ≤ 2*(population n)^2) :
    Coupled (turnFactor n a D r l) (wired R d P W m hne h hk hm)
      (Feed.play hne R d (reflected L W m hne ha) g hk hm) :=
  (reflected_sim L W m hne hc hD ha).coupled hne R d h g hk hm

end PathPrinting.Forest.Arbor
