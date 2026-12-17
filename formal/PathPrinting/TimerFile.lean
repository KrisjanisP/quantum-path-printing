module

public import PathPrinting.BitStep

@[expose] public section
namespace PathPrinting.Timer.Chip
open Bits

/-- One extra cell gives a fixed top tap even at depth zero. The
occupied prefix is determined by the calling syntax, not by a scan. -/
structure File (d w : ℕ) where
  arg : BitVec w
  bit : Bool
  room : BitVec w
  now : BitVec w
  limit : BitVec w
  saved : Fin (d+1) → BitVec w × Bool

inductive Op
  | spend
  | push
  | pop
  deriving DecidableEq

variable {d w : ℕ} {S : Type}

def slots (d : ℕ) := 13+2*(d+1)
def layers (w : ℕ) := 3*w+18

def File.reach (s : File d w) := s.now + s.arg
def File.fits (s : File d w) := s.reach.ule s.limit
def File.stop (s : File d w) := if s.fits then s.reach else s.limit

def File.down (s : File d w) (i : Fin (d+1)) : BitVec w × Bool :=
  if i.val = 0 then (s.limit,s.fits) else s.saved ⟨i.val-1,by omega⟩

def File.up (s : File d w) (i : Fin (d+1)) : BitVec w × Bool :=
  if h : i.val+1 < d+1 then s.saved ⟨i.val+1,h⟩ else (0,false)

/-- Raw word semantics. The width invariant is needed only for the
interpretation as natural times, not for serializing the gates. -/
def step (op : Op) (s : File d w) : File d w :=
  match op with
  | .spend => {s with bit := s.fits, room := s.limit-s.now, now := s.stop}
  | .push => {s with bit := s.fits, room := s.limit-s.now, limit := s.stop, saved := s.down}
  | .pop => {s with bit := (s.saved 0).2, limit := (s.saved 0).1, saved := s.up}

def cells (f : S → File d w) : Bank S w :=
  List.ofFn (fun j : Fin (d+1) => fun s => ((f s).saved j).1) ++
  List.ofFn (fun j : Fin (d+1) => flag w (fun s => ((f s).saved j).2))

def image (f : S → File d w) : Bank S w :=
  (fun s => (f s).arg) :: flag w (fun s => (f s).bit) :: (fun s => (f s).room) ::
  (fun s => (f s).now) :: (fun s => (f s).limit) :: cells f

theorem cells_length (f : S → File d w) : (cells f).length = 2*(d+1) := by
  simp only [cells,List.length_append,List.length_ofFn]
  omega

theorem image_length (f : S → File d w) : (image f).length ≤ slots d := by
  simp only [image,List.length_cons,cells_length,slots]
  omega

abbrev layout (d w : ℕ) := image (id : File d w → File d w)
def pattern (s : File d w) := encode (slots d) (layout d w) s

theorem encode_image (f : S → File d w) (s : S) :
    encode (slots d) (image f) s = pattern (f s) := by
  have h : image f = (layout d w).map (fun x => x ∘ f) := by
    simp only [layout,image,cells,List.map_cons,List.map_append,List.map_ofFn]
    rfl
  rw [h]
  funext ⟨j,i⟩
  simp [pattern,encode]

end PathPrinting.Timer.Chip
