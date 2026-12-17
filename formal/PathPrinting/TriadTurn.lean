module

public import PathPrinting.TriadStrict
public import PathPrinting.TriadBorrow

@[expose] public section
namespace PathPrinting.Blocks.Triad

variable {k h d l w : ℕ}

abbrev Board (k h d : ℕ) := Hear h × Panel k h d × Bool
def ready (t : Bool) : Board k h d := (quiet false,clear,t)

inductive Switch (k h d : ℕ)
  | compare (g : TurnGate h)
  | trySide (rev : Bool) (g : Chip k h d)
  | useSide (rev : Bool)

abbrev Net (k h d : ℕ) := List (Switch k h d)

def side (v : Names h) (r : Bool) := if r then v.swap else v

/-- Two static wirings, selected only at the output. The unused
orientation also runs and uncomputes its entire panel. -/
def Switch.act (v : Names h) : Switch k h d → Board k h d → Board k h d
  | .compare g, (b,c,t) => (listen v.2 (specialize v.1 g) b,c,t)
  | .trySide r g, (b,c,t) => (b,g.act (side v r) c,t)
  | .useSide r, (b,c,t) => (b,c,t ^^ (decide (b.2 = r) && result c))

theorem Switch.inv (v : Names h) (g : Switch k h d) : Function.Involutive (g.act v) := by
  rintro ⟨b,c,t⟩
  cases g with
  | compare g => exact congrArg (fun z => (z,c,t)) (listen_inv _ _ b)
  | trySide r g => exact congrArg (fun z => (b,z,t)) (Chip.inv _ g c)
  | useSide r =>
    let a := (decide (b.2 = r) && result c)
    change (b,c,((t ^^ a) ^^ a)) = (b,c,t)
    cases a <;> cases t <;> rfl

def orientation (k h d : ℕ) : Net k h d := (turn h).map Switch.compare

theorem orientation_run (v : Names h) (c : Panel k h d) (t : Bool) :
    sweep Switch.act v (orientation k h d) (quiet false,c,t) =
      (quiet (decide (v.2.val < v.1.val)),c,t) := by
  have hr : sweep listen v.2 ((turn h).map (specialize v.1)) (quiet false) =
      quiet (decide (v.2.val < v.1.val)) := by
    rw [listen_run]
    change (Ripple.Code.run _ (Ripple.blank _ false)).2 = _
    rw [turn_run,Bool.false_xor]
    rfl
  rw [sweep,List.foldl_map] at hr
  exact (sweep_map Switch.act v Switch.compare (fun g => listen v.2 (specialize v.1 g))
    (fun z => (z,c,t)) (fun _ _ => rfl) _ (quiet false)).trans
      (congrArg (fun z => (z,c,t)) hr)

def testSide (r : Bool) (f : List (Chip k h d)) : Net k h d :=
  f.map (Switch.trySide r) ++ [.useSide r] ++ f.reverse.map (Switch.trySide r)

theorem testSide_run (v : Names h) (r : Bool) (f : List (Chip k h d))
    (b : Hear h) (t : Bool) :
    sweep Switch.act v (testSide r f) (b,clear,t) =
      (b,clear,t ^^ (decide (b.2 = r) && result (sweep Chip.act (side v r) f clear))) := by
  have val (p : List (Chip k h d)) (c : Panel k h d) (x : Bool) :
      sweep Switch.act v (p.map (Switch.trySide r)) (b,c,x) =
        (b,sweep Chip.act (side v r) p c,x) :=
    sweep_map Switch.act v (Switch.trySide r) (Chip.act (side v r)) (fun z => (b,z,x))
      (fun _ _ => rfl) _ c
  rw [testSide,sweep_append,sweep_append,val f]
  let c := sweep Chip.act (side v r) f clear
  change sweep Switch.act v _ (b,c,t ^^ (decide (b.2 = r) && result c)) = _
  rw [val f.reverse,sweep_back _ _ (Chip.inv _)]

def ordered (f : List (Chip k h d)) : Net k h d :=
  orientation k h d ++ testSide false f ++ testSide true f ++ (orientation k h d).reverse

theorem ordered_run (v : Names h) (f : List (Chip k h d)) (t : Bool) :
    sweep Switch.act v (ordered f) (ready t) =
      ready (t ^^ result (sweep Chip.act (side v (decide (v.2.val < v.1.val))) f clear)) := by
  rw [ordered,ready,sweep_append,sweep_append,sweep_append,orientation_run,
    testSide_run,testSide_run,← orientation_run,sweep_back _ _ (Switch.inv _)]
  cases (decide (v.2.val < v.1.val)) <;> simp [quiet,ready]

def gates (l h w : ℕ) := 2*(2*h+1)+2*(2*panelCost l h w+1)

theorem ordered_length (p : Layers k h d l) (hp : ∀ j, (p j).length ≤ w) (a q : ℕ) :
    (ordered (inspect p a q)).length ≤ gates l h w := by
  have hb := inspect_length p hp a q
  simp only [ordered,orientation,testSide,List.length_append,List.length_reverse,
    List.length_singleton,List.length_map,turn_length,gates]
  omega

end PathPrinting.Blocks.Triad
