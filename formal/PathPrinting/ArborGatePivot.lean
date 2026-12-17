module

public import PathPrinting.ArborGateCenter

@[expose] public section
namespace PathPrinting.Physical.LocalBit
open Forest

variable {I J Z : Type}

def pivotPair (c : List (Gate I J)) (p : Probe I J) :=
  around (c.map (Gate.mount (left I J Unit)))
    [.toggle (output p),.sign (p.mount (left I J Unit))]

theorem pivotPair_length (c : List (Gate I J)) (p : Probe I J) :
    (pivotPair c p).length = 2*c.length+2 := by
  rw [pivotPair,around_length,List.length_map]
  rfl

variable [DecidableEq J]

theorem pivotPair_run (x : Bits I) (c : List (Gate I J)) (p : Probe I J)
    (w : Bits (J ⊕ Unit) → ℝ) (z : Bits J) (b : Bool) :
    SignedGate.run x (pivotPair c p) w (glue z (single b)) =
      if p.value x (run x c z) then -w (glue z (single (!b))) else w (glue z (single b)) := by
  let t := c.map (Gate.mount (left I J Unit))
  let a := run x c z
  let u := p.mount (left I J Unit)
  have hr (m : Bool) : run x t.reverse (glue a (single m)) = glue z (single m) := by
    change run x t.reverse (glue (run x c z) (single m)) = _
    rw [← (left_fits x (single m)).program c z,run_reverse]
  rw [pivotPair,around_run,(left_fits x (single b)).program]
  change (if u.value x (glue a (single b))
    then -w (run x t.reverse ((output p).act x (glue a (single b))))
    else w (run x t.reverse ((output p).act x (glue a (single b))))) = _
  rw [output_act,hr,(left_fits x (single b)).probe a p]
  change _ = if p.value x a then _ else _
  cases p.value x a <;> simp

theorem Flips.pivot {x : Bits I} {c : List (Gate I J)} {e : Z ≃ Bits J} {f : Halo.Latch Z}
    (h : Flips x c e f) (p : Probe I J) (on : Bool)
    (hp : ∀ z, p.value x (e z) = (on && f.read z))
    (v : Bool → Z → ℝ) (z : Z) (b : Bool) :
    SignedGate.run x (pivotPair c p)
      (fun w => v (w (.inr ())) (e.symm (w ∘ Sum.inl))) (glue (e z) (single b)) =
      f.apply (Halo.negateSwap on) v b z := by
  rw [pivotPair_run,h.acts,hp,Halo.Latch.apply_eq,Halo.negateSwap]
  have hh (t : Bool) : (glue (e z) (single t) ∘ Sum.inl) = e z := rfl
  simp only [hh,Equiv.symm_apply_apply]
  rfl

set_option synthInstance.maxSize 1024

variable {N d r l k p q : ℕ}

def pivotCode (n : ℕ) (f : TagFields N) (p d r l k : ℕ) :=
  pivotPair (midCode n f p d r l k) (pivotFlag N d r l k)

theorem pivot_length (n : ℕ) (f : TagFields N) (p d r l k : ℕ) :
    (pivotCode n f p d r l k).length =
      2*((Halo.empty (d+(r+l*r))).cost + (Halo.below (Nat.clog 2 N) n).cost +
        ((Halo.targets N f p).cost + (Halo.empty k).cost)) + 2 := by
  rw [pivotCode,pivotPair_length,mid_length]

noncomputable def gatePivot (n : ℕ) (f : TagFields N) (v : IdWord N) (dst : Word d)
    (ys : Replies r l) (on : Bool)
    (x : Halo.Aisle p q → Halo.Foyer N p q d r l → ℝ)
    (i : Halo.Aisle p q) (y : Halo.Foyer N p q d r l) : ℝ :=
  let e := midBank N d r l (p+q)
  SignedGate.run (midIn on v dst ys i.2) (pivotCode n f p d r l (p+q))
    (fun w => x (w (.inr ()),i.2) (e.symm (w ∘ Sum.inl),y.2)) (glue (e y.1) (single i.1))

theorem gatePivot_eq (n : ℕ) (f : TagFields N) (v : IdWord N) (dst : Word d)
    (ys : Replies r l) (on : Bool) :
    gatePivot (p := p) (q := q) n f v dst ys on = Halo.pivot n f v dst ys on := by
  funext x i y
  exact (mid_flips n f p on v dst ys i.2).pivot _ on (pivotFlag_value n f p on v dst ys i.2)
    (fun b z => x (b,i.2) (z,y.2)) y.1 i.1

end PathPrinting.Physical.LocalBit
