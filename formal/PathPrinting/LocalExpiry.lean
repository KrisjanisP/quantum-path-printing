module

public import PathPrinting.LocalMass

@[expose] public section
noncomputable section
namespace PathPrinting.Deferred.Example
open Filter Topology

def word : List Bool := [true,false]

def oracle : Unit → Unit := fun _ => ()

def state : Bank Unit ℂ := WithLp.toLp 2 fun _ => 1

theorem state_norm : ‖state‖ = 1 := by
  rw [PiLp.norm_eq_of_L2]
  simp [state]

def deterministicStep (c : Bool) (u : List Bool) : Stage (Bank Unit ℂ) Unit Bool Bool where
  op _ := LinearMap.id
  complete _ _ := by simp
  out _ := (some c,u)

private theorem eval_step (c : Bool) (u w : List Bool) (v : Bank Unit ℂ)
    (f : Machine.Reward Unit ℂ Bool Bool) :
    (deterministicStep c u).eval w v f = f (some c,w ++ u) v := by
  simp [deterministicStep,Stage.eval]

/-- Control `false` writes once and transfers to `true`. At `true`, the
machine either queries and halts or loops without writing, according to `loops`. -/
def writeMachine (loops : Bool) : Machine Unit Unit ℂ Unit Bool Bool where
  init := some false
  start := state
  normalized := state_norm
  instruction
    | false => some (deterministicStep true word)
    | true => if loops then some (deterministicStep true []) else none
  query _ _ := LinearIsometryEquiv.refl ℂ ℂ
  after _ := none
  pad := ()

private theorem gap_write (loops : Bool) (j : ℕ) (f : Machine.Reward Unit ℂ Bool Bool) :
    (writeMachine loops).gap (j+1) f (some false,[]) state =
      (writeMachine loops).gap j f (some true,word) state :=
  eval_step _ _ _ _ _

private theorem gap_query (j : ℕ) (f : Machine.Reward Unit ℂ Bool Bool) :
    (writeMachine false).gap j f (some true,word) state = f (some true,word) state := by
  cases j <;> rfl

private theorem gap_halt (j : ℕ) (f : Machine.Reward Unit ℂ Bool Bool) (v : Bank Unit ℂ) :
    (writeMachine false).gap j f (none,word) v = f (none,word) v := by
  cases j <;> rfl

private theorem gap_loop (j : ℕ) (f : Machine.Reward Unit ℂ Bool Bool) :
    (writeMachine true).gap j f (some true,word) state = f (some true,word) state := by
  induction j with
  | zero => rfl
  | succ j ih =>
    exact (eval_step true [] word state ((writeMachine true).gap j f)).trans (by
      simpa only [List.append_nil] using ih)

/-- At every positive local fuel bound the loop has printed the goal
word and is still at live control `true`. -/
theorem loop_gap (j : ℕ) (f : Machine.Reward Unit ℂ Bool Bool) :
    (writeMachine true).gap (j+1) f (some false,[]) state = f (some true,word) state := by
  rw [gap_write,gap_loop]

theorem finite_halt_one (j : ℕ) :
    (writeMachine false).success (j+1) oracle word 1 = 1 := by
  rw [Machine.success]
  change (writeMachine false).gap (j+1)
    ((writeMachine false).boundary (j+1) oracle word 1) (some false,[]) state = _
  rw [gap_write,gap_query]
  change (writeMachine false).gap (j+1) (Press.leaf word) (none,word) state = _
  rw [gap_halt]
  simp [Press.leaf,state_norm]

theorem finite_halt_zero (j : ℕ) :
    (writeMachine false).success j oracle word 0 = 0 := by
  cases j with
  | zero => simp [Machine.success,Machine.gap,Machine.boundary,writeMachine,Press.leaf]
  | succ j =>
    rw [Machine.success]
    change (writeMachine false).gap (j+1)
      ((writeMachine false).boundary (j+1) oracle word 0) (some false,[]) state = _
    rw [gap_write,gap_query]
    simp [Machine.boundary,Press.leaf]

theorem finite_loop_zero (j T : ℕ) (target : List Bool) :
    (writeMachine true).success j oracle target T = 0 := by
  cases j with
  | zero =>
    change (writeMachine true).boundary 0 oracle target T (some false,[]) state = _
    exact (writeMachine true).expired 0 oracle target T _ _ rfl
  | succ j =>
    rw [Machine.success]
    change (writeMachine true).gap (j+1)
      ((writeMachine true).boundary (j+1) oracle target T) (some false,[]) state = _
    rw [loop_gap]
    exact (writeMachine true).expired (j+1) oracle target T _ _ rfl

theorem halt_probability_one : (writeMachine false).probability 1 oracle word = 1 := by
  apply tendsto_nhds_unique ((writeMachine false).tends 1 oracle word)
  refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨1,?_⟩)
  intro j hj
  cases j with
  | zero => omega
  | succ j => exact (finite_halt_one j).symm

theorem halt_probability_zero : (writeMachine false).probability 0 oracle word = 0 :=
  tendsto_nhds_unique ((writeMachine false).tends 0 oracle word)
    (tendsto_const_nhds.congr fun j => (finite_halt_zero j).symm)

theorem loop_probability_zero (T : ℕ) (target : List Bool) :
    (writeMachine true).probability T oracle target = 0 :=
  tendsto_nhds_unique ((writeMachine true).tends T oracle target)
    (tendsto_const_nhds.congr fun j => (finite_loop_zero j T target).symm)

end PathPrinting.Deferred.Example
