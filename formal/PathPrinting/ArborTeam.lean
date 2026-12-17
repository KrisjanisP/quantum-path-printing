module

public import PathPrinting.ArborWordStation
public import PathPrinting.ArborFinish

@[expose] public section
namespace PathPrinting.Forest.Arbor
open Dialogue Physical

variable {n a : ℕ} (s t : Fin n) (ha : a+22 ≤ digits n) (D : ℕ)

/-- Select the executable numbering and supply the capacity total by
multiplication. No graph, raw oracle, output prefix or cost log is read. -/
def numericCode :
    TurnCode (numberedSetup s t (Line.positive ha)) (seats n D) a (DriverToken n a) :=
  directCode _ ha _ (massSeats n D) (massSeats_eq n D)

theorem numericCode_correct : (numericCode s t ha D).Correct :=
  directCode_correct _ ha _ _ (massSeats_eq n D)

def wordEnter := (numericCode s t ha D).enterWord ha

def wordStep := (numericCode s t ha D).nextWord ha

theorem word_tracks (x : StreamState (Fin n) a) (m : Balance (Fin n)) :
    Tracks (wordStep s t ha D) (wordEnter s t ha D x m)
      (countSchedule (numberedSetup s t (Line.positive ha)) (seats n D) a x m.val) :=
  (numericCode_correct s t ha D).word_tracks ha x m

theorem word_unroll (fallback) (x : StreamState (Fin n) a) (m : Balance (Fin n)) :
    Dialogue.Instruction.unroll (wordStep s t ha D) fallback (codes (Fin n) a)
      (wordEnter s t ha D x m) =
      countSchedule (numberedSetup s t (Line.positive ha)) (seats n D) a x m.val := by
  rw [countSchedule_eq]
  exact (numericCode_correct s t ha D).word_unroll ha fallback x m

noncomputable section

def wordConsole : Console s t ha D :=
  cast (congrArg (fun b => Station b (seats n D) a)
    (numberedSetup_eq s t (Line.positive ha)))
    ((numericCode s t ha D).wordStation (numericCode_correct s t ha D) ha)

theorem wordConsole_eq : HEq (wordConsole s t ha D)
    ((numericCode s t ha D).wordStation (numericCode_correct s t ha D) ha) :=
  cast_heq _ _

theorem wordConsole_fields :
    (wordConsole s t ha D).State = SavedWord n a ∧
      HEq (wordConsole s t ha D).step (wordStep s t ha D) ∧
      HEq (wordConsole s t ha D).enter (wordEnter s t ha D) := by
  have aux {b b' : Setup (Fin n)} (x : Station b (seats n D) a)
      (y : Station b' (seats n D) a) (e : b = b') (h : HEq x y) :
      x.State = y.State ∧ HEq x.step y.step ∧ HEq x.enter y.enter := by
    subst b'
    have := eq_of_heq h
    subst y
    exact ⟨rfl,HEq.rfl,HEq.rfl⟩
  exact aux _ _ (numberedSetup_eq s t (Line.positive ha)).symm (wordConsole_eq s t ha D)

theorem word_rig : ∃ R : Rig s t ha D, R.console = wordConsole s t ha D := by
  obtain ⟨eng,h⟩ := arithmetic s t ha D
  let C := wordConsole s t ha D
  exact ⟨⟨C,eng,numeric_turn (ha := ha) C,h,dirty s t ha D⟩,rfl⟩

end
end PathPrinting.Forest.Arbor
