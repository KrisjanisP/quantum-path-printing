module

public import PathPrinting.ArborGateRun
public import PathPrinting.ArborGateMark

@[expose] public section
namespace PathPrinting.Physical.LocalBit
open Forest

set_option synthInstance.maxSize 1024

abbrev MidRail (N d r l k : ℕ) :=
  ((Rail (d+(r+l*r)) ⊕ Unit) ⊕ (Rail (Nat.clog 2 N+1) ⊕ Unit)) ⊕
    ((MarkRail (Direction.width N) ⊕ Unit) ⊕ (Rail k ⊕ Unit))

def midBank (N d r l k : ℕ) : Halo.Mid N d r l k ≃ Bits (MidRail N d r l k) :=
  join (join (join (rail _) single) (join (rail _) single))
    (join (join (markBank _) single) (join (rail _) single))

/-- The range and mark tests share the same vertex wires. There is
one further input for the enable sector, read only by the pivot. -/
abbrev MidIn (N d r l k : ℕ) :=
  Unit ⊕ Fin (d+(r+l*r)) ⊕ Fin (Nat.clog 2 N) ⊕ Fin k

variable {N d r l k : ℕ}

noncomputable def midIn (on : Bool) (v : IdWord N) (dst : Word d) (ys : Replies r l)
    (i : Fin (2^k)) : Bits (MidIn N d r l k) :=
  glue (single on) (glue (Halo.spectators d r l dst ys) (glue (binaryWord v) (binaryWord i)))

def midCode (n : ℕ) (f : TagFields N) (p d r l k : ℕ) :
    List (Gate (MidIn N d r l k) (MidRail N d r l k)) :=
  together (together
    (route (fun i => .inr (.inl i)) (zeroCircuit (d+(r+l*r))).code)
    (route (fun i => .inr (.inr (.inl i))) (rangeCircuit _ n).code))
    (together
      (route (fun i => .inr (.inr (.inl i))) (markCircuit N f p).code)
      (route (fun i => .inr (.inr (.inr i))) (zeroCircuit k).code))

theorem mid_flips (n : ℕ) (f : TagFields N) (p : ℕ) (on : Bool) (v : IdWord N)
    (dst : Word d) (ys : Replies r l) (i : Fin (2^k)) :
    Flips (midIn on v dst ys i) (midCode n f p d r l k) (midBank N d r l k)
      (Halo.center n f p v dst ys i) := by
  let x := midIn on v dst ys i
  let w := Halo.spectators d r l dst ys
  have ha := (zeroCircuit (d+(r+l*r))).flips (fun j => .inr (.inl j)) x
    (indexBits _ w) (binary_index w).symm
  have hb := (rangeCircuit (Nat.clog 2 N) n).flips (fun j => .inr (.inr (.inl j))) x v rfl
  have hc := (markCircuit N f p).flips (fun j => .inr (.inr (.inl j))) x v rfl
  have he := (zeroCircuit k).flips (fun j => .inr (.inr (.inr j))) x i rfl
  exact (ha.pair hb (· && ·)).pair (hc.pair he (fun t z => !t && z)) (· && ·)

theorem mid_length (n : ℕ) (f : TagFields N) (p d r l k : ℕ) :
    (midCode n f p d r l k).length =
      (Halo.empty (d+(r+l*r))).cost + (Halo.below (Nat.clog 2 N) n).cost +
        ((Halo.targets N f p).cost + (Halo.empty k).cost) := by
  simp only [midCode,together,route,List.length_append,List.length_map,Circuit.length]

def pivotFlag (N d r l k : ℕ) : Probe (MidIn N d r l k) (MidRail N d r l k) where
  tap := ![.input (.inl ()), .work (.inl (.inl (.inr ()))), .work (.inl (.inr (.inr ()))),
    .work (.inr (.inl (.inr ()))), .work (.inr (.inr (.inr ())))]
  table y := y 0 && ((y 1 && y 2) && (!y 3 && y 4))

theorem pivotFlag_value (n : ℕ) (f : TagFields N) (p : ℕ) (on : Bool) (v : IdWord N)
    (dst : Word d) (ys : Replies r l) (i : Fin (2^k)) (z : Halo.Mid N d r l k) :
    (pivotFlag N d r l k).value (midIn on v dst ys i) (midBank _ _ _ _ _ z) =
      (on && (Halo.center n f p v dst ys i).read z) := rfl

end PathPrinting.Physical.LocalBit
