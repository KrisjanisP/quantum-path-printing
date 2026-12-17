module

public import PathPrinting.ArborGateCapture
public import PathPrinting.ArborGateSign

@[expose] public section
namespace PathPrinting.Physical.LocalBit

variable {I J K L Z V X G : Type} [DecidableEq J] [DecidableEq L]

theorem Place.Fits.program {a : Place I J K L} {x : Bits I} {y : Bits K}
    {pack : Bits J → Bits L} (h : a.Fits x y pack) (c : List (Gate I J)) (z : Bits J) :
    run y (c.map (Gate.mount a)) (pack z) = pack (run x c z) :=
  Blocks.Triad.sweep_map Gate.act y (Gate.mount a) (Gate.act x) pack h.act c z

def together (c : List (Gate I J)) (d : List (Gate I L)) : List (Gate I (J ⊕ L)) :=
  c.map (Gate.mount (left _ _ _)) ++ d.map (Gate.mount (right _ _ _))

theorem run_together (x : Bits I) (c : List (Gate I J)) (d : List (Gate I L))
    (z : Bits J) (w : Bits L) :
    run x (together c d) (glue z w) = glue (run x c z) (run x d w) := by
  rw [together,run_append,(left_fits x w).program,(right_fits x (run x c z)).program]

def route (v : I → K) (c : List (Gate I J)) : List (Gate K J) :=
  c.map (Gate.mount (feed _ (some ∘ v)))

theorem route_run (v : I → K) (x : Bits K) (c : List (Gate I J)) (z : Bits J) :
    run x (route v c) z = run (x ∘ v) c z :=
  (feed_fits (J := J) (some ∘ v) (x ∘ v) x (fun _ => rfl)).program c z

/-- Local code implements one latch on an arbitrary initial bank, with
the number of instructions equal to its recorded cost. -/
structure Flips (x : Bits I) (c : List (Gate I J)) (e : Z ≃ Bits J) (f : Halo.Latch Z) : Prop where
  acts : ∀ z, run x c (e z) = e (f.flip z)
  length : c.length = f.cost

theorem Flips.pair {x : Bits I} {c : List (Gate I J)} {d : List (Gate I L)}
    {e : Z ≃ Bits J} {a : V ≃ Bits L} {f : Halo.Latch Z} {g : Halo.Latch V}
    (h : Flips x c e f) (k : Flips x d a g) (op : Bool → Bool → Bool) :
    Flips x (together c d) (join e a) (f.pair g op) := by
  constructor
  · rintro ⟨z,w⟩
    change run x _ (glue (e z) (a w)) = glue (e (f.flip z)) (a (g.flip w))
    rw [run_together,h.acts,k.acts]
  · simp only [together,List.length_append,List.length_map,h.length,k.length,Halo.Latch.pair]

theorem Circuit.flips {f : Halo.Test X G Z} {input : X → Bits I} {bank : Z ≃ Bits J}
    (c : Circuit f input bank) (v : I → K) (x : Bits K) (u : X) (hv : x ∘ v = input u) :
    Flips x (route v c.code) (join bank single) (f.latch u) := by
  constructor
  · rintro ⟨z,b⟩
    rw [route_run,hv,c.capture]
    rfl
  · simp only [route,List.length_map,c.length,Halo.Test.latch]

theorem SignedGate.append (x : Bits I) (a b : List (SignedGate I J)) (v : Bits J → ℝ) :
    SignedGate.run x (a ++ b) v = SignedGate.run x b (SignedGate.run x a v) := by
  induction a generalizing v with
  | nil => rfl
  | cons g a ih => exact ih (g.act x v)

/-- The amplitude pullback runs a list of involutions in reverse order. -/
theorem toggles (x : Bits I) (c : List (Gate I J)) (v : Bits J → ℝ) (z : Bits J) :
    SignedGate.run x (c.map SignedGate.toggle) v z = v (run x c.reverse z) := by
  induction c generalizing v with
  | nil => rfl
  | cons g c ih =>
    rw [List.reverse_cons,run_append,List.map_cons,SignedGate.run,ih]
    rfl

def around (c : List (Gate I J)) (d : List (SignedGate I J)) :=
  c.map SignedGate.toggle ++ d ++ c.reverse.map SignedGate.toggle

omit [DecidableEq J] in
theorem around_length (c : List (Gate I J)) (d : List (SignedGate I J)) :
    (around c d).length = 2*c.length + d.length := by
  simp only [around,List.length_append,List.length_map,List.length_reverse]
  omega

theorem around_run (x : Bits I) (c : List (Gate I J)) (d : List (SignedGate I J))
    (v : Bits J → ℝ) (z : Bits J) :
    SignedGate.run x (around c d) v z =
      SignedGate.run x d (fun w => v (run x c.reverse w)) (run x c z) := by
  rw [around,SignedGate.append,SignedGate.append,toggles,List.reverse_reverse]
  exact congrArg (fun w => SignedGate.run x d w (run x c z)) (funext (toggles x c v))

end PathPrinting.Physical.LocalBit
