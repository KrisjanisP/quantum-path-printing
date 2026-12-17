module

public import PathPrinting.ArborGateRead
public import PathPrinting.ArborGrounded

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor
open Physical Physical.LocalBit

variable {n a D r l : ℕ} {A T Z M X : Type} [DecidableEq M] {s t : Fin n}
  {B : Adapter (Fin n) A (Nat.clog 2 D) r l}
  {P : Selector.Pinout (digits n) B} {C : Chip (naming n) B T Z}
  {L : Ingress.Leads P C} (H : Harness L M) (W : Word (digits n+Nat.clog 2 D) → Word r)
  (m : Scratch (digits n)) (hne : s ≠ t) (ha : a+22 ≤ digits n)

theorem Event.retag_twice (x : Event n a X) (c d : Reader.Counts) :
    (x.retag c).retag d = x.retag d := by cases x <;> rfl

theorem Feed.Sim.compose {ha : a+22 ≤ digits n} {j k : ℕ} {x y z : Feed s t ha D}
    (h : Sim j x y) (g : Sim k y z) : Sim (k*j) x z := by
  intro i
  obtain ⟨⟨hc,hl⟩,he⟩ := h i
  obtain ⟨⟨hc',hl'⟩,he'⟩ := g i
  exact ⟨⟨hc'.trans hc,by rw [Nat.mul_assoc]; exact hl'.trans (Nat.mul_le_mul_left k hl)⟩,
    he'.trans ((congrArg (fun e => Event.retag (z i).fee e) he).trans (Event.retag_twice _ _ _))⟩

theorem bit_sim : Feed.Sim 5 (grounded L W m hne ha) (bitFeed H W m hne ha) := by
  intro i
  unfold grounded bitFeed Feed.install
  by_cases hi : opOK i
  · rw [dite_eq_left hi,dite_eq_left hi]
    exact Order.bitRead_spec H W m ha _ _
  · rw [dite_eq_right hi,dite_eq_right hi]
    exact ⟨⟨rfl,Nat.le_mul_of_pos_left _ (by decide)⟩,(Event.retag_self _).symm⟩

variable [DecidableEq A] [Fintype Z] (hc : C.Fits) (O : A → Word r)
  (hw : ∀ i, W (P.address i) = O i)
include hc hw

theorem bit_relay (hD : D ≤ population n) :
    Feed.Sim (5*turnFactor n a D r l) (gated s t ha P W m hne) (bitFeed H W m hne ha) := by
  have hg := bit_sim H W m hne ha
  rw [grounded_eq L W m hne ha hc O hw] at hg
  exact (reflected_sim L W m hne hc hD ha).compose hg

theorem Order.bitRead_fee (o : Order n a X) (h : o.Ready) :
    o.resetFee (Ingress.resetKey P s) h ≤
      2*(digits n+Nat.clog 2 D)*(o.bitRead H W m s ha h).extra.2 := by
  have he := (congrArg Event.extra (o.bitRead_spec (s := s) H W m ha h).2).trans
    (Event.retag_extra _ _)
  rw [he]
  exact o.zeroRead_fee L W m ha hc O hw h

end PathPrinting.Forest.Arbor
