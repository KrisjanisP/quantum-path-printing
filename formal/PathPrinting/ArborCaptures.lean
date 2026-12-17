module

public import PathPrinting.ArborAlive
public import PathPrinting.ArborSignalWire

@[expose] public section
namespace PathPrinting.Physical.Halo

/-- A set of independent controls on a slice where the input wires are
fixed. Only the captured bits are consulted by the controlled operation. -/
structure Latch (Z : Type) where
  fresh : Z
  flip : Z → Z
  back : Function.Involutive flip
  read : Z → Bool
  cost : ℕ

variable {X G Z Y I : Type}

def Test.latch (f : Test X G Z) (x : X) : Latch (Z × Bool) :=
  ⟨(f.seed,false),fun z => f.capture x z.1 z.2,fun ⟨z,b⟩ => f.restore x z b,Prod.snd,f.cost⟩

namespace Latch

def pair (f : Latch Z) (g : Latch Y) (k : Bool → Bool → Bool) : Latch (Z × Y) :=
  ⟨(f.fresh,g.fresh),fun z => (f.flip z.1,g.flip z.2),
    fun _ => Prod.ext (f.back _) (g.back _),fun z => k (f.read z.1) (g.read z.2),f.cost+g.cost⟩

def out (f : Latch Z) := f.read (f.flip f.fresh)

theorem pair_out (f : Latch Z) (g : Latch Y) (k : Bool → Bool → Bool) :
    (f.pair g k).out = k f.out g.out := rfl

/-- In the amplitude action each of the two permutations is read
backwards. Both are involutions, including on noninitial scratch. -/
def switch (f : Latch Z) (x : I → Z → ℝ) : I → Z → ℝ := fun i z => x i (f.flip z)

def apply (f : Latch Z) (U : Bool → (I → ℝ) → I → ℝ) (x : I → Z → ℝ) : I → Z → ℝ :=
  f.switch (fun i z => U (f.read z) (fun j => f.switch x j z) i)

theorem apply_eq (f : Latch Z) (U : Bool → (I → ℝ) → I → ℝ) (x : I → Z → ℝ) (i : I) (z : Z) :
    f.apply U x i z = U (f.read (f.flip z)) (fun j => x j z) i := by
  simp only [apply,switch,f.back z]

end Latch

theorem Test.latch_out (f : Test X G Z) (x : X) : (f.latch x).out = f.bit x := rfl

open Blocks.Triad Forest

abbrev Mid (N d r l k : ℕ) :=
  ((Hear (d+(r+l*r)) × Bool) × (Hear (Nat.clog 2 N+1) × Bool)) ×
    ((Beacon.Store (Direction.width N) × Bool) × (Hear k × Bool))

variable {N d r l k : ℕ}

def center (n : ℕ) (f : TagFields N) (p : ℕ) (v : Fin (2^Nat.clog 2 N))
    (dst : Word d) (ys : Replies r l) (i : Fin (2^k)) : Latch (Mid N d r l k) :=
  let a := (empty (d+(r+l*r))).latch (indexBits _ (spectators d r l dst ys))
  let b := (below (Nat.clog 2 N) n).latch v
  let c := (targets N f p).latch v
  let e := (empty k).latch i
  (a.pair b (· && ·)).pair (c.pair e (fun t z => !t && z)) (· && ·)

def rest (N d r l k : ℕ) : Mid N d r l k :=
  (((quiet false,false),(quiet false,false)),((Beacon.start _,false),(quiet false,false)))

theorem center_fresh (n : ℕ) (f : TagFields N) (p : ℕ) (v : Fin (2^Nat.clog 2 N))
    (dst : Word d) (ys : Replies r l) (i : Fin (2^k)) :
    (center n f p v dst ys i).fresh = rest N d r l k := rfl

def negateSwap (on b : Bool) (x : Bool → ℝ) (j : Bool) : ℝ :=
  if on && b then -x (!j) else x j

theorem center_apply (n : ℕ) (f : TagFields N) (p : ℕ) (v : Fin (2^Nat.clog 2 N))
    (dst : Word d) (ys : Replies r l) (i : Fin (2^k))
    (on : Bool) (x : Bool → Mid N d r l k → ℝ) (j : Bool) :
    (center n f p v dst ys i).apply (negateSwap on) x j (rest N d r l k) =
      if (on && silent dst ys && (below (Nat.clog 2 N) n).bit v && !(targets N f p).bit v) &&
          (empty k).bit i then -x (!j) (rest N d r l k) else x j (rest N d r l k) := by
  rw [Latch.apply_eq]
  have hr : (center n f p v dst ys i).read
      ((center n f p v dst ys i).flip (rest N d r l k)) = (center n f p v dst ys i).out := rfl
  rw [hr]
  simp only [negateSwap,center,Latch.pair_out,Test.latch_out,silent,Bool.and_assoc]

end PathPrinting.Physical.Halo
