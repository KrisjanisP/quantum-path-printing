module

public import PathPrinting.ArborLabels
public import PathPrinting.ArborLocals
public import PathPrinting.ArborOffice
public import PathPrinting.ArborProbes
public import PathPrinting.ArborUses
public import PathPrinting.StreamSpace

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor
open Dialogue

set_option synthInstance.maxSize 1024

def replyWidth (a : ℕ) := tapeWidth (a+3)+531

def driverWidth (a : ℕ) := officeWidth (a+2) (replyWidth (a+2)) + (replyWidth (a+2)+1)

variable {V : Type} [Fintype V] {a : ℕ} (b : Setup V) (c : V → ℕ)

/-- Every legal component call, including an entire fresh pair of tapes.
The same estimate holds for every value of the site's non-clock fields. -/
theorem lower_packed (ha : a+20 ≤ Nat.clog 2 (Fintype.card V)) (i : Call V a)
    (hi : callOK i) :
    Packed (q := panel b c a) (replies b c a) (lower b c i)
      (Nat.clog 2 (Fintype.card V)) (replyWidth a) := by
  have hl : 1 ≤ Nat.clog 2 (Fintype.card V) := by omega
  have h₁ : 120 ≤ replyWidth a := by unfold replyWidth; omega
  have h₂ : 530 ≤ replyWidth a := by unfold replyWidth; omega
  cases i with
  | scale => exact Packed.mono (scale_seats b c ha) h₁
  | draw =>
    have ht : Fintype.card (Symbol V a) ≤ 2^(tapeWidth (a+3)*Nat.clog 2 (Fintype.card V)) :=
      tape_card (.nil : (⊥ : SimpleGraph V).Walk b.s b.s) 0 (a+3) (by omega)
    have h := Room.of_bits hl ht
    have one : Room (2^Nat.clog 2 (Fintype.card V)) 1 0 := ⟨h.base,by simp⟩
    exact (single (.draw : Op b c a)).mono
      ((one.add h).relax (e := replyWidth a) (by unfold replyWidth; omega)).bits
  | root T z => exact Packed.mono (root_seats b c ha T z) h₁
  | edge u m x y =>
    unfold lower edgeOp
    exact Packed.mono ((search_seats b c u (some m) ha hi x y).post _) h₂
  | estimate u =>
    unfold lower estimateOp
    exact Packed.mono ((search_seats b c u none ha hi u.x u.x).post _) h₂
  | read u k => exact Packed.mono (lookup_seats b c u ha hi k) h₁
  | tag u x y U B => exact Packed.mono (tag_seats b c u ha hi x y U B) h₁

/-- At the outer interface some reply types are infinite. It suffices to
cover the terminal labels of the lowered calls, taking *all* micro replies. -/
theorem driver_packed (ha : a+22 ≤ Nat.clog 2 (Fintype.card V)) (x : StreamState V a) :
    Packed (q := panel b c (a+2)) (replies b c (a+2)) (driver b c a x)
      (Nat.clog 2 (Fintype.card V)) (driverWidth a) := by
  let l := Nat.clog 2 (Fintype.card V)
  let d := replyWidth (a+2)
  have call (i : Call V (a+2)) :
      ∃ S : Finset (Reply i), S.card ≤ 2^(d*l) ∧
        (callOK i → Cover (q := panel b c (a+2)) (replies b c (a+2)) S (lower b c i) (2^(d*l))) := by
    by_cases h : callOK i
    · have hp : Seats (lower b c i) (2^(d*l)) := lower_packed b c ha i h
      obtain ⟨S,hS,hs⟩ := hp.outputs (replies_full _ _ _)
      exact ⟨S,hS,fun _ => hp.cover hs⟩
    · exact ⟨∅,by simp,fun he => (h he).elim⟩
  choose F hf hr using call
  have hp := program_packed b (F := F) (d := d) ha hf x
  have hl : 1 ≤ l := by dsimp [l]; omega
  have one : Room (2^l) 1 0 := ⟨(Room.full hl 1).base,by simp⟩
  have total := (Room.full hl (officeWidth (a+2) d)).mul ((Room.full hl d).add one)
  exact (FitsSize.replace hp (program_ok b a x) (lower b c) hr).mono
    (total.relax (e := driverWidth a) (by unfold driverWidth d; omega)).bits

def turnWidth (a : ℕ) := driverWidth a + 400 + 1

theorem schedule_packed (ha : a+22 ≤ Nat.clog 2 (Fintype.card V)) (x : StreamState V a)
    (m : ℕ) (hm : m < 2^(400*Nat.clog 2 (Fintype.card V))) :
    Packed (q := panel b c (a+2)) (replies b c (a+2)) (schedule b c a x m)
      (Nat.clog 2 (Fintype.card V)) (turnWidth a) := by
  have hl : 1 ≤ Nat.clog 2 (Fintype.card V) := by omega
  have debitRoom := Room.of_bits hl (Nat.succ_le_of_lt hm)
  have two : Room (2^Nat.clog 2 (Fintype.card V)) 2 1 :=
    ⟨debitRoom.base,by simpa using debitRoom.base⟩
  exact (clipped (driver_packed b c ha x) m).mono
    (((Room.full hl (driverWidth a)).mul debitRoom).mul two).bits

end PathPrinting.Forest.Arbor
