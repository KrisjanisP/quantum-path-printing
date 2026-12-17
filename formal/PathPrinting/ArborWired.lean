module

public import PathPrinting.ArborAccessLaw

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor
open Physical
open Selector (Pinout inflate)

variable {n a D r l K M : ℕ} {A : Type} {s t : Fin n} {ha : a+22 ≤ digits n}
    {B : Adapter (Fin n) A (Nat.clog 2 D) r l}

def expandBill (n D : ℕ) : Columns →+ Columns :=
  let base : Book →+ Book := (inflate n (digits n) (Nat.clog 2 D)).prodMap (AddMonoidHom.id _)
  let pulse := base.prodMap (AddMonoidHom.id ℕ)
  (pulse.prodMap (AddMonoidHom.id ℕ)).prodMap (AddMonoidHom.id ℕ)

def Receipt.expand (D : ℕ) (z : Receipt n) : Receipt n :=
  (z.1, expandBill n D z.2)

variable (R : Rig s t ha D) (d : Dirty s t ha D) (P : Pinout (digits n) B)
    (W : Word (digits n+Nat.clog 2 D) → Word r) (m : Scratch (digits n)) (hne : s ≠ t)

def Energized (ha : a+22 ≤ digits n) : Prop :=
  ∀ i, (gated s t ha P W m hne i).Normal

def routedBill (i : Index s t ha D) : Columns :=
  let z := gated s t ha P W m hne i
  ((((z.fee,z.extra,coin i,0),(job i).wordTicks),1),chalk R.engine d hne i)

/-- Every request uses the routed interpreter and its own actual script
counts. The raw function on address words is the only oracle input. -/
def wired (h : Energized P W m hne ha) (hk : K ≤ population n) (hm : M ≤ 2*(population n)^2) :
    Paid (Receipt n) :=
  R.console.replay (fun i => (gated s t ha P W m hne i).sample (h i))
    (routedBill R d P W m hne) ((((0,0,0,1),0),0),0)
    (streamFuel (population n)) none (allowance ha hk hm)

variable [DecidableEq A] (O : A → Word r) (ho : ∀ a, W (P.address a) = O a)
  (h : Powered s t ha B O m hne)

include ho h in
theorem energized : Energized P W m hne ha := by
  intro i
  rw [gated_eq s t ha P W m hne O ho,Event.reprice_normal]
  exact h i

include ho in
theorem routedBill_eq (i : Index s t ha D) :
    routedBill R d P W m hne i = expandBill n D (billing R.engine d B O m hne i) := by
  simp only [routedBill,gated_eq s t ha P W m hne O ho,Event.reprice_fee,Event.reprice_extra]
  rfl

include ho in
theorem wired_eq (g : Energized P W m hne ha)
    (hk : K ≤ population n) (hm : M ≤ 2*(population n)^2) :
    wired R d P W m hne g hk hm =
      (receipt R.console R.engine d B O m hne h hk hm).send (Receipt.expand D) := by
  have hg : (fun i => (gated s t ha P W m hne i).sample (g i)) = answer s t ha B O m hne h := by
    funext i
    suffices ∀ hg : (gated s t ha P W m hne i).Normal,
        (gated s t ha P W m hne i).sample hg = answer s t ha B O m hne h i from this (g i)
    rw [gated_eq s t ha P W m hne O ho]
    intro _
    exact Event.reprice_sample _ _ (h i)
  have he := funext (routedBill_eq R d P W m hne O ho)
  rw [wired,hg,he,receipt,R.console.replay_eq,R.console.replay_eq]
  have hop : expandBill n D ((((0,0,0,1),0),0),0) = ((((0,0,0,1),0),0),0) := by
    change ((((inflate n (digits n) (Nat.clog 2 D) 0,0,0,1),0),0),0) = _
    rw [map_zero]
  have he' := record_map _ _ _ (answer s t ha B O m hne h) (billing R.engine d B O m hne)
    ((((0,0,0,1),0),0),0) (expandBill n D) (streamFuel (population n)) none (allowance ha hk hm)
  rw [hop] at he'
  exact he'.symm

end PathPrinting.Forest.Arbor
