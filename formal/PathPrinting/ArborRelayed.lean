module

public import PathPrinting.ArborGuarded
public import PathPrinting.ArborSuite

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor
open Physical

abbrev Feed {n a : ℕ} (s t : Fin n) (ha : a+22 ≤ digits n) (D : ℕ) :=
  (i : Index s t ha D) → Event n a (Output i)

variable {n a D r l K M j : ℕ} {A T Z : Type} {s t : Fin n} {ha : a+22 ≤ digits n}
  {B : Adapter (Fin n) A (Nat.clog 2 D) r l}
  {P : Selector.Pinout (digits n) B} {C : Chip (naming n) B T Z}
  (L : Ingress.Leads P C) (W : Word (digits n+Nat.clog 2 D) → Word r)
  (m : Scratch (digits n)) (hne : s ≠ t)

def screened (ha : a+22 ≤ digits n) : Feed s t ha D := fun i =>
  if h : opOK i then (job i).filterRead L W m s ha (order_sound s t _ D ⊥ hne ha i h).ready
    else (job i).unused

namespace Feed

def Normal (e : Feed s t ha D) := ∀ i, (e i).Normal

def Sim (j : ℕ) (e f : Feed s t ha D) := ∀ i, Reader.Within j (e i).fee (f i).fee ∧
  f i = (e i).retag (f i).fee

variable {e f : Feed s t ha D}

theorem Sim.normal (h : Sim j e f) (he : Normal e) : Normal f := by
  intro i
  rw [(h i).2,Event.retag_normal]
  exact he i

theorem Sim.samples (h : Sim j e f) (he : Normal e) (hf : Normal f) (i : Index s t ha D) :
    (f i).sample (hf i) = (e i).sample (he i) := by
  suffices ∀ hn : (f i).Normal, (f i).sample hn = (e i).sample (he i) from this _
  rw [(h i).2]
  exact fun _ => Event.retag_sample _ _ (he i)

variable (R : Rig s t ha D) (d : Dirty s t ha D)

def bill (e : Feed s t ha D) (i : Index s t ha D) : Columns :=
  let z := e i
  ((((z.fee,z.extra,coin i,0),(job i).wordTicks),1),chalk R.engine d hne i)

def play (e : Feed s t ha D) (g : Normal e) (hk : K ≤ population n)
    (hm : M ≤ 2*(population n)^2) : Paid (Receipt n) :=
  R.console.replay (fun i => (e i).sample (g i)) (bill hne R d e)
    ((((0,0,0,1),0),0),0) (streamFuel (population n)) none (allowance ha hk hm)

theorem Sim.billing (h : Sim j e f) (i : Index s t ha D) :
    Align j (bill hne R d e i) (bill hne R d f i) :=
  ⟨(h i).1,congrArg (fun x => (x,coin i,0))
    ((congrArg Event.extra (h i).2).trans (Event.retag_extra _ _)),rfl,rfl,rfl⟩

theorem Sim.coupled (h : Sim j e f) (he : Normal e) (hf : Normal f)
    (hk : K ≤ population n) (hm : M ≤ 2*(population n)^2) :
    Coupled j (play hne R d e he hk hm) (play hne R d f hf hk hm) := by
  rw [play,play,funext (h.samples he hf)]
  exact R.console.couple _ _ _ _ (fun i _ => h.billing hne R d i) _ _ _

end Feed

variable [Fintype Z] (hc : C.Fits) (hD : D ≤ population n)
include hc hD

theorem screened_sim (ha : a+22 ≤ digits n) :
    Feed.Sim (gain n a D l) (gated s t ha P W m hne) (screened L W m hne ha) := by
  intro i
  unfold screened gated
  by_cases hi : opOK i
  · rw [dite_eq_left hi,dite_eq_left hi]
    exact Order.filterRead_spec L W m hc hD s ha _ _
  · rw [dite_eq_right hi,dite_eq_right hi]
    exact ⟨⟨rfl,Nat.le_mul_of_pos_left _ (gain_pos n a D l)⟩,(Event.retag_self _).symm⟩

theorem screened_coupled (R : Rig s t ha D) (d : Dirty s t ha D)
    (h : Energized P W m hne ha) (g : Feed.Normal (screened L W m hne ha))
    (hk : K ≤ population n) (hm : M ≤ 2*(population n)^2) :
    Coupled (gain n a D l) (wired R d P W m hne h hk hm)
      (Feed.play hne R d (screened L W m hne ha) g hk hm) :=
  (screened_sim L W m hne hc hD ha).coupled hne R d h g hk hm

end PathPrinting.Forest.Arbor
