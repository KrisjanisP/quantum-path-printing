module

public import PathPrinting.ArborGuardBank
public import PathPrinting.ArborCutRow
public import PathPrinting.ArborScatter
public import PathPrinting.ArborCutSkip
public import PathPrinting.ArborCutWord

@[expose] public section
namespace PathPrinting.Forest.Screen
open Blocks.Triad SeedWalk Physical.Ingress

variable {n a T : ℕ}

abbrev Votes (n a : ℕ) := ArrayStore (RowStore (hashBits n)) (listSize n (a+5))
abbrev Store (n a : ℕ) :=
  Hear (Nat.clog 2 n) × Votes n a × SkipStore (2*Nat.clog 2 n)
abbrev Ballot (n a : ℕ) := Stage (Row (hashBits n)) (listSize n (a+5))

inductive Gate (n a : ℕ) where
  | order (g : TurnGate (Nat.clog 2 n))
  | cast (g : Ballot n a)
  | except (g : Skip (2*Nat.clog 2 n))

def start (n a : ℕ) : Store n a :=
  (quiet false,readyArray (clean _) _,freshSkip _)

def verdict (z : Store n a) : Bool := !z.2.1.2.2.2 && different z.2.2

/-- Every row and skip tap sees the same orientation bit. `edge_bit`
and `pair_bit` expose the two possible endpoint wires for each index. -/
def Gate.act (v : Names (Nat.clog 2 n)) : Gate n a → Store n a → Store n a
  | .order g, (b,c,t) => (listen v.2 (specialize v.1 g) b,c,t)
  | .cast g, (b,c,t) => (b,Stage.act Row.act (edgeInput n (pair n (side v b.2))) g c,t)
  | .except g, (b,c,t) => (b,c,g.act (pair n (side v b.2)) t)

theorem Gate.inv (v : Names (Nat.clog 2 n)) (g : Gate n a) : Function.Involutive (g.act v) := by
  rintro ⟨b,c,t⟩
  cases g with
  | order g => exact congrArg (fun z => (z,c,t)) (listen_inv _ _ b)
  | cast g => exact congrArg (fun z => (b,z,t)) (Stage.inv Row.act Row.inv _ _ c)
  | except g => exact congrArg (fun z => (b,c,z)) (g.inv _ t)

def lineup (p : Fin (listSize n (a+5)) → List (Row (hashBits n)))
    (s : Option (PairWord n)) : List (Gate n a) :=
  (turn _).map Gate.order ++ (array p).map Gate.cast ++ (skip s).map Gate.except

theorem lineup_run (p : Fin (listSize n (a+5)) → List (Row (hashBits n)))
    (s : Option (PairWord n)) (x y : IdWord n) :
    verdict (sweep Gate.act (x,y) (lineup (n := n) (a := a) p s) (start n a)) =
      (!(sweep (Stage.act Row.act) (edgeInput n (sortedId n x y)) (array p)
        (readyArray (clean _) _)).2.2.2 && decide (some (sortedId n x y) ≠ s)) := by
  let v : Names (Nat.clog 2 n) := (x,y)
  let b := quiet (h := Nat.clog 2 n) (decide (y.val < x.val))
  have ho (c : Votes n a) (t : SkipStore (2*Nat.clog 2 n)) :
      sweep (Gate.act (a := a) (n := n)) v ((turn _).map Gate.order) (quiet false,c,t) =
        (b,c,t) :=
    (sweep_map Gate.act v Gate.order (fun g => listen y (specialize x g))
      (fun z => (z,c,t)) (fun _ _ => rfl) _ (quiet false)).trans
      (congrArg (fun z => (z,c,t)) (turn_result x y))
  have hc (c : Votes n a) (t : SkipStore (2*Nat.clog 2 n)) :
      sweep (Gate.act (a := a) (n := n)) v ((array p).map Gate.cast) (b,c,t) =
        (b,sweep (Stage.act Row.act) (edgeInput n (pair n (side v b.2))) (array p) c,t) :=
    sweep_map Gate.act v Gate.cast (Stage.act Row.act _) (fun z => (b,z,t))
      (fun _ _ => rfl) _ c
  have ht (c : Votes n a) (t : SkipStore (2*Nat.clog 2 n)) :
      sweep (Gate.act (a := a) (n := n)) v ((skip s).map Gate.except) (b,c,t) =
        (b,c,sweep Skip.act (pair n (side v b.2)) (skip s) t) :=
    sweep_map Gate.act v Gate.except (Skip.act _) (fun z => (b,c,z)) (fun _ _ => rfl) _ t
  have hp : pair n (side v b.2) = sortedId n x y := pair_sorted n x y
  rw [lineup,start,sweep_append,sweep_append,ho,hc,ht,hp,verdict,skip_run]

def visitRow (s : Hash.Seed (hashBits n)) (k : ℕ) :=
  row s 0 0 ⟨2^hashBits n / 2^k,Nat.lt_succ_of_le (Nat.div_le_self _ _)⟩

/-- The torus points and cut levels are classical data. Only the row
being executed needs a hash workspace. This list prices its execution;
generation of the classical coefficients is a separate task. -/
def gates (hu : 0 < Nat.clog 2 n) (f : CutFields n (a+5) T) : List (Gate n a) :=
  match f with
  | none => []
  | some (w,L,s) =>
    lineup (fun i => visitRow (n := n) (seeds (tapeLayouts n hu).1 w i)
      (startLog n (a+5) T - baseLog n * (L i).val)) s

def guard (hu : 0 < Nat.clog 2 n) (f : CutFields n (a+5) T) :
    Guard (Nat.clog 2 n) (Gate n a) (Store n a) :=
  ⟨gates hu f,Gate.act,Gate.inv,start n a,verdict⟩

theorem guard_run (hu : 0 < Nat.clog 2 n) (f : CutFields n (a+5) T) (x y : IdWord n) :
    (guard hu f).out ((guard hu f).process (x,y)) = CutFields.scan hu f x y := by
  rcases f with _ | ⟨w,L,s⟩
  · rfl
  rw [CutFields.scan_eq]
  change verdict (sweep Gate.act (x,y) (gates hu (some (w,L,s))) (start n a)) = _
  rw [gates,lineup_run,CutFields.keep]
  congr 2
  apply array_run
  intro i b
  rw [visitRow,row_run,Hash.below_eq]
  simp only [pow_zero,mul_one,Nat.div_one,hashValue,scale]
  rfl

end PathPrinting.Forest.Screen
