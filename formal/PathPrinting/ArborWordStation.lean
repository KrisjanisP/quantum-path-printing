module

public import PathPrinting.ArborStepProgram
public import PathPrinting.ArborStreamPocket

@[expose] public section
namespace PathPrinting.Forest.Arbor
open Dialogue

abbrev driverSpan (n a : ℕ) :=
  outerWidth n (a+2)+(0+(1+(1+parcelWidth n (a+2))))

def driverPocket (n a : ℕ) : Pocket (DriverToken n a) (driverSpan n a) :=
  (Pocket.word _).pair (Pocket.unit.pair (Pocket.word _).opt.opt)

abbrev wordSpan (n a : ℕ) := streamSpan n a + (1+(400*digits n+driverSpan n a))
abbrev SavedWord (n a : ℕ) := Fin (wordSpan n a) → Bool
abbrev Record (n a : ℕ) := DirectState (Fin n) a (DriverToken n a)

variable {n a : ℕ} (v : Fin n) (ha : a+22 ≤ digits n)

def recordCodec : FieldCodec (Record n a) (wordSpan n a) :=
  let r := Pocket.fin (2^(400*digits n)) (400*digits n) le_rfl
  ((streamPocket v ha).pair (r.pair (driverPocket n a)).opt).total (none,none)

theorem record_roundtrip (z : Record n a) :
    (recordCodec v ha).get ((recordCodec v ha).put z) = z :=
  (recordCodec v ha).get_put z

include ha in
theorem driverSpan_le : driverSpan n a ≤ driverWidth a * digits n := by
  simp only [driverSpan,outerWidth,parcelWidth,driverWidth,Nat.add_mul,one_mul]
  omega

include v ha in
theorem wordSpan_le : wordSpan n a ≤ stationWidth a * digits n := by
  have hs := streamSpan_le v ha
  have ht := driverSpan_le ha
  simp only [wordSpan,stationWidth,turnWidth,Nat.add_mul,one_mul] at hs ⊢
  omega

variable {ha} {b : Setup (Fin n)} {c : Fin n → ℕ}
  (p : TurnCode b c a (DriverToken n a))

def TurnCode.enterWord (ha : a+22 ≤ digits n) (x : StreamState (Fin n) a) (m : Balance (Fin n)) :
    SavedWord n a := (recordCodec b.s ha).put (p.initial x m)

/-- Read one saved word and return either a completed turn or a request
with a word-valued continuation. No dialogue is an argument to this code. -/
def TurnCode.nextWord (ha : a+22 ≤ digits n) (z : SavedWord n a) :
    Dialogue.Instruction (runPanel b c (a+2)) (Turn (Fin n) a) (SavedWord n a) :=
  let d := recordCodec b.s ha
  (p.next (d.get z)).recode d.put

variable {p}

theorem TurnCode.Correct.word_tracks (h : p.Correct) (ha : a+22 ≤ digits n)
    (x : StreamState (Fin n) a) (m : Balance (Fin n)) :
    Tracks (p.nextWord ha) (p.enterWord ha x m) (countSchedule b c a x m.val) :=
  (h.tracks x m).recode (recordCodec b.s ha).put
    (by intro z; rw [TurnCode.nextWord,record_roundtrip])

theorem TurnCode.Correct.word_unroll (h : p.Correct) (ha : a+22 ≤ digits n)
    (fallback) (x : StreamState (Fin n) a) (m : Balance (Fin n)) :
    Dialogue.Instruction.unroll (p.nextWord ha) fallback (codes (Fin n) a)
      (p.enterWord ha x m) = schedule b c a x m.val := by
  have ht := h.word_tracks ha x m
  rw [countSchedule_eq] at ht
  apply ht.unroll (replies_full _ _ _)
  apply Dialogue.FitsSize.mono (schedule_packed b c ha x m.val m.isLt)
  exact Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right _ (show turnWidth a ≤ stationWidth a by unfold stationWidth; omega))

/-- The finite type witness belongs to the proof interface. Entry and
transition are computed on the bit vector using the explicit codec. -/
noncomputable def TurnCode.wordStation (p : TurnCode b c a (DriverToken n a))
    (h : p.Correct) (ha : a+22 ≤ digits n) : Station b c a where
  State := SavedWord n a
  room := by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
    exact Nat.pow_le_pow_right (by decide) (wordSpan_le b.s ha)
  step := p.nextWord ha
  enter := p.enterWord ha
  exact_turn := h.word_unroll ha

end PathPrinting.Forest.Arbor
