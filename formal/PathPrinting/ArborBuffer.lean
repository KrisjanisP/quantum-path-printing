module

public import PathPrinting.ArborDigits
public import PathPrinting.ArborShelves

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor
open Physical
open scoped Classical

set_option synthInstance.maxSize 1024
variable {n a D r l K M : ℕ} {X A : Type} [Fintype A] [DecidableEq A] {s t : Fin n}
  {ha : a+22 ≤ digits n}

abbrev Engines := ∀ b, Bits.immediate.Engine b

def Order.Dirty : {X : Type} → Order n a X → Type
  | _, .save _ | _, .flip => Unit
  | _, .walk L => Bits.Deck 6 (Bits.width L.width)

def Order.chalk (e : Engines) :
    {X : Type} → (o : Order n a X) → o.Ready → o.Dirty → ℕ
  | _, .save _, _, _ | _, .flip, _, _ => 0
  | _, .walk L, h, d => ((e L.width).observe (L.input h) L.stages d).2.2

theorem Order.chalk_le (e : Engines) {o : Order n a X} (h : o.Arithmetic e)
    (hr : o.Ready) (d : o.Dirty) :
    o.chalk e hr d ≤ pencil (digits n)*o.wordTicks := by
  cases o with
  | save | flip => exact Nat.zero_le _
  | walk => exact ((h hr).2 d).2

abbrev job (i : Index s t ha D) := order (numbered s t (Line.positive ha)) D i

abbrev Dirty (s t : Fin n) (ha : a+22 ≤ digits n) (D : ℕ) :=
  ∀ i : Index s t ha D, (job i).Dirty

theorem dirty (s t : Fin n) (ha : a+22 ≤ digits n) (D : ℕ) :
    Nonempty (Dirty s t ha D) := by
  have init {Y : Type} (o : Order n a Y) : Nonempty o.Dirty := by
    cases o <;> unfold Order.Dirty <;> infer_instance
  exact ⟨fun i => Classical.choice (init (job i))⟩

variable (e : Engines) (d : Dirty s t ha D) (hne : s ≠ t)

def chalk (i : Index s t ha D) : ℕ :=
  if hi : opOK i then (job i).chalk e (order_sound s t _ D ⊥ hne ha i hi).ready (d i)
  else 0

theorem chalk_le (i : Index s t ha D) (hi : opOK i) :
    chalk e d hne i ≤ pencil (digits n)*(job i).wordTicks := by
  rw [chalk,dite_eq_left hi]
  exact Order.chalk_le e (Order.arithmetic ha e _) _ _

variable (C : Console s t ha D) (B : Adapter (Fin n) A (Nat.clog 2 D) r l)
  (O : A → Word r) (m : Scratch (digits n))

abbrev Archive (K M : ℕ) := Cabinet C B O m hne K M × Fin (2^(880*digits n))

theorem archive_card (hD : D ≤ population n) (hA : Fintype.card A ≤ 2^(2*digits n))
    (hk : K ≤ population n) (hm : M ≤ 2*(population n)^2) :
    Fintype.card (Archive hne C B O m K M) ≤
      2^((activeWidth a+880)*digits n + r*(l+1)) := by
  unfold Archive
  rw [Fintype.card_prod,Fintype.card_fin]
  refine (Nat.mul_le_mul_right _ (cabinet_card C B O m hne hD hA hk hm)).trans_eq ?_
  rw [← pow_add]
  congr 1
  ring

end PathPrinting.Forest.Arbor
