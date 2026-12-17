module

public import PathPrinting.TableDecodeList
public import PathPrinting.FrameBound

@[expose] public section
namespace PathPrinting.Electrical.Spool
open Balls.Table

variable {V I : Type} {d m : ℕ}

def frameRead (w : FrameCode V I) : Frame V I :=
  ⟨⟨w.1,w.2.1,w.2.2.1⟩,w.2.2.2.1,w.2.2.2.2⟩

/-- Every input word decodes to a bounded state. Gaps in an invalid
input are discarded. On written words this restores the stack in order. -/
def restore : Store V I d → Option (State V I d) :=
  Option.map fun w => ⟨w.1,readList frameRead w.2,readList_length _ _⟩

theorem restore_pack (s : Option (State V I d)) : restore (pack s) = s := by
  cases s with
  | none => rfl
  | some s =>
    rcases s with ⟨a,l,h⟩
    simp only [restore,pack,Option.map_some,Option.some.injEq,State.mk.injEq]
    exact ⟨trivial,readList_pack h (fun _ _ => rfl)⟩

def boot (d m : ℕ) : Banks V I d m :=
  (none,⟨Script.fuel d+1,by omega⟩,⟨m,by omega⟩)

def advance (b : Banks V I d m) (y : Option (State V I d)) (t : ℕ) : Banks V I d m :=
  (pack y,⟨b.2.1.val-1,lt_of_le_of_lt (Nat.sub_le ..) b.2.1.isLt⟩,
    ⟨b.2.2.val-t,lt_of_le_of_lt (Nat.sub_le ..) b.2.2.isLt⟩)

theorem advance_read (b : Banks V I d m) (y : Option (State V I d)) (t : ℕ) :
    let b' := advance b y t
    restore b'.1 = y ∧ b'.2.1.val = b.2.1.val-1 ∧ b'.2.2.val = b.2.2.val-t :=
  ⟨restore_pack y,rfl,rfl⟩

end PathPrinting.Electrical.Spool
