module

public import PathPrinting.ArborReturn
public import PathPrinting.ArborPulseBook
public import PathPrinting.ArborPanelBits

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor
open Physical
open scoped Classical GraphFlow

set_option synthInstance.maxSize 1024

variable {n a D r l K M : ℕ} {X A : Type} [Fintype A] {s t : Fin n}
  {ha : a+22 ≤ digits n}

/-- Inactive experiments need no cursor. A walk can have one multiplication
in flight while its stage and the rolling power remain live. -/
def Order.Buffer : {X : Type} → Order n a X → Type
  | _, .save _ | _, .flip => Unit
  | _, .walk L => Bits.immediate.Cursor L.width L.stages × Fin (2^(2*Bits.width L.width))

instance bufferFinite (o : Order n a X) : Fintype o.Buffer := by
  cases o <;> unfold Order.Buffer <;> infer_instance

theorem Order.buffer_card {o : Order n a X} {w : ℕ} (h : o.Pulse w) (hr : o.Ready) :
    Fintype.card o.Buffer ≤ 2^(268*digits n) := by
  cases o with
  | save | flip => exact (Fintype.card_unit.le).trans (Nat.one_le_pow _ _ (by decide))
  | walk L => exact (h hr).2.1

def Event.Bank (A : Type) : {X : Type} → Event n a X → Type
  | _, .pure _ | _, .toss => Unit
  | _, @read _ _ I _ _ _ => Bool × A × I

instance bankFinite (e : Event n a X) : Fintype (e.Bank A) := by
  cases e <;> unfold Event.Bank <;> infer_instance

theorem Event.bank_card {e : Event n a X} {w : ℕ} (h : e.Room A w) :
    Fintype.card (e.Bank A) ≤ 2^w := by
  cases e with
  | pure | toss => exact (Fintype.card_unit.le).trans (Nat.one_le_pow _ _ (by decide))
  | read => exact h

abbrev Console (s t : Fin n) (ha : a+22 ≤ digits n) (D : ℕ) :=
  Station (numbered s t (Line.positive ha)) (seats n D) a

abbrev Answers (i : Index s t ha D) :=
  ↥(replies (numbered s t (Line.positive ha)) (seats n D) (a+2) i)

theorem answers_card (i : Index s t ha D) :
    Fintype.card (Answers i) ≤ 2^(replyWidth (a+2)*digits n) := by
  rw [Fintype.card_coe]
  have hl : 1 ≤ digits n := by omega
  have hz : 2 ≤ 2^digits n := by simpa using Nat.pow_le_pow_right (show 0 < 2 by decide) hl
  have hh : 3 ≤ replyWidth (a+2) := by unfold replyWidth; omega
  have two : Room (2^digits n) 2 1 := ⟨hz,by simpa⟩
  have one : Room (2^digits n) 1 0 := ⟨hz,by simp⟩
  cases i with
  | reserve => exact Finset.card_le_univ _ |>.trans (Fintype.card_unit.le.trans (one.relax (by omega)).bits)
  | draw =>
    have ht := tape_card (.nil : (⊥ : SimpleGraph (Fin n)).Walk s s) 0 (a+2+3)
      (by change a+2+3+17 ≤ digits n; omega)
    exact (Finset.card_le_univ _).trans (ht.trans
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))))
  | flag =>
    have hi : Function.Injective (fun e : Search.Wire (Fin n) => sortedEnds e.val) := by
      intro x y he
      apply Subtype.ext
      dsimp only at he
      rw [← namedEnds_sorted,← namedEnds_sorted] at he
      rw [← namedEnds_spec x.val,he,namedEnds_spec]
    have hv : Room (2^digits n) (population n) 1 :=
      ⟨hz,by rw [pow_one]; exact Nat.le_pow_clog (by decide) _⟩
    have h := Fintype.card_le_of_injective _ hi
    rw [Fintype.card_prod] at h
    apply (Finset.card_le_univ _).trans
    change Fintype.card (Option (Search.Wire (Fin n))) ≤ _
    rw [Fintype.card_option]
    exact (Nat.add_le_add_right h _).trans (((hv.mul hv).add one).relax hh).bits
  | scale | root | pin | pair =>
    exact (Finset.card_le_univ _).trans (Fintype.card_bool.le.trans (two.relax (by omega)).bits)

def bufferWidth (a : ℕ) := 400 + replyWidth (a+2) + 268 + namedWidth a + 187

def activeWidth (a : ℕ) := stationWidth a + bufferWidth a

variable [DecidableEq A] (C : Console s t ha D) (B : Adapter (Fin n) A (Nat.clog 2 D) r l)
  (O : A → Word r) (m : Scratch (digits n)) (hne : s ≠ t)

/-- `Named` already contains the writer countdowns. The observation
journal is external. -/
abbrev Holding (K M : ℕ) (i : Index s t ha D) :=
  Balance (Fin n) × Answers i ×
    (order (numbered s t (Line.positive ha)) D i).Buffer × Named n a K M ×
    (packet s ha B O m t hne i).Bank A

theorem holding_card (hD : D ≤ population n) (hA : Fintype.card A ≤ 2^(2*digits n))
    (hk : K ≤ population n) (hm : M ≤ 2*(population n)^2) (i : Index s t ha D) (hi : opOK i) :
    Fintype.card (Holding B O m hne K M i) ≤
      2^(bufferWidth a*digits n + r*(l+1)) := by
  have hb : Fintype.card (Balance (Fin n)) ≤ 2^(400*digits n) := (Fintype.card_fin _).le
  have hu := Order.buffer_card (order_pulse hne i hi)
    (order_sound s t _ D ⊥ hne ha i hi).ready
  have hw := Event.bank_card (packet_room s t ha B O m hne hD hA i)
  unfold Holding
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_prod,Fintype.card_prod]
  refine (Nat.mul_le_mul hb (Nat.mul_le_mul (answers_card i)
    (Nat.mul_le_mul hu (Nat.mul_le_mul (named_card s ha hm hk) hw)))).trans ?_
  simp only [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold bufferWidth
  exact le_of_eq (by ring)

/-- Storage at a fixed request, before accounting for which request is live. -/
abbrev Active (K M : ℕ) (i : Index s t ha D) :=
  C.State × Holding B O m hne K M i

theorem active_card (hD : D ≤ population n) (hA : Fintype.card A ≤ 2^(2*digits n))
    (hk : K ≤ population n) (hm : M ≤ 2*(population n)^2) (i : Index s t ha D) (hi : opOK i) :
    Fintype.card (Active C B O m hne K M i) ≤
      2^(activeWidth a*digits n + r*(l+1)) := by
  unfold Active
  rw [Fintype.card_prod]
  conv_rhs => rw [activeWidth,Nat.add_mul,Nat.add_assoc,pow_add]
  exact Nat.mul_le_mul C.room (holding_card B O m hne hD hA hk hm i hi)

end PathPrinting.Forest.Arbor
