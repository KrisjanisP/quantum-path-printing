module

public import PathPrinting.ArborFoldCheck

@[expose] public section
namespace PathPrinting.Physical.LocalBit

/-- Five controls suffice even for the two row flags, two skip bits and
the bound bit of a mark. The table is independent of the address space. -/
abbrev Truth := (Fin 5 → Bool) → Bool

theorem truth_count : Fintype.card Truth = 2^32 := by
  rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  rfl

abbrev Bits (J : Type) := J → Bool

inductive Source (I J : Type) where
  | low
  | input (i : I)
  | work (j : J)

variable {I J K L : Type}

def Source.get (x : Bits I) (z : Bits J) : Source I J → Bool
  | .low => false
  | .input i => x i
  | .work j => z j

structure Probe (I J : Type) where
  tap : Fin 5 → Source I J
  table : Truth

def Probe.value (p : Probe I J) (x : Bits I) (z : Bits J) : Bool :=
  p.table fun k => (p.tap k).get x z

structure Gate (I J : Type) where
  dst : J
  probe : Probe I J
  safe : ∀ k, probe.tap k ≠ .work dst

def Gate.unary (j : J) (u : Source I J) (f : Bool → Bool) (h : u ≠ .work j) : Gate I J :=
  ⟨j,⟨fun _ => u,fun y => f (y 0)⟩,fun _ => h⟩

def Gate.binary (j : J) (u v : Source I J) (f : Bool → Bool → Bool)
    (h : u ≠ .work j) (e : v ≠ .work j) : Gate I J :=
  ⟨j,⟨fun k => if k = 0 then u else v,fun y => f (y 0) (y 1)⟩,
    fun k => by dsimp; split <;> assumption⟩

variable [DecidableEq J]

def Gate.act (x : Bits I) (g : Gate I J) (z : Bits J) : Bits J :=
  Function.update z g.dst (z g.dst ^^ g.probe.value x z)

theorem Gate.stable (x : Bits I) (g : Gate I J) (z : Bits J) :
    g.probe.value x (g.act x z) = g.probe.value x z := by
  apply congrArg g.probe.table
  funext k
  have e := g.safe k
  cases h : g.probe.tap k with
  | low | input => rfl
  | work j =>
    have hj : j ≠ g.dst := fun h' => e (h.trans (congrArg Source.work h'))
    exact Function.update_of_ne hj _ _

theorem Gate.inv (x : Bits I) (g : Gate I J) : Function.Involutive (g.act x) := by
  intro z
  change Function.update (g.act x z) g.dst
    (g.act x z g.dst ^^ g.probe.value x (g.act x z)) = _
  rw [g.stable]
  simp [Gate.act,Function.update_idem,Function.update_eq_self]

theorem Gate.unary_act (x : Bits I) (z : Bits J) (j : J) (u : Source I J)
    (f : Bool → Bool) (h : u ≠ .work j) :
    (Gate.unary j u f h).act x z = Function.update z j (z j ^^ f (u.get x z)) := rfl

theorem Gate.binary_act (x : Bits I) (z : Bits J) (j : J) (u v : Source I J)
    (f : Bool → Bool → Bool) (h : u ≠ .work j) (e : v ≠ .work j) :
    (Gate.binary j u v f h e).act x z =
      Function.update z j (z j ^^ f (u.get x z) (v.get x z)) := rfl

def run (x : Bits I) (c : List (Gate I J)) (z : Bits J) : Bits J :=
  Blocks.Triad.sweep Gate.act x c z

theorem run_reverse (x : Bits I) (c : List (Gate I J)) (z : Bits J) :
    run x c.reverse (run x c z) = z :=
  Blocks.Triad.sweep_back _ _ (Gate.inv x) _ _

theorem run_append (x : Bits I) (c d : List (Gate I J)) (z : Bits J) :
    run x (c ++ d) z = run x d (run x c z) :=
  Blocks.Triad.sweep_append _ _ _ _ _

end PathPrinting.Physical.LocalBit
