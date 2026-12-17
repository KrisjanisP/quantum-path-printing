module

public import PathPrinting.TossRun

@[expose] public section
noncomputable section
namespace PathPrinting.Hidden

/-- A local move samples the next state and a block of writes. A query
uses only its encoded answer to choose the next state. -/
inductive Move (I A C V : Type) : Type 1 where
  | «local» (p : PMF (Option C × List V))
  | ask {B : Type} [Fintype B] (i : I) (code : A → B) (k : B → Option C)

/-- The controller can revisit states, but does not read the accumulated output. -/
structure Clerk (I A C V : Type) where
  start : Option C
  command : C → Move I A C V

namespace Clerk
variable {I A C V : Type} (p : Clerk I A C V)

/-- Recognize a halt even with no fuel left. A live state with no fuel,
or a query with no budget left, fails without returning an output. -/
def run (p : Clerk I A C V) : ℕ → ℕ → (I → A) → Option C → List V → PMF (Option (List V))
  | _, _, _, none, v => PMF.pure (some v)
  | 0, _, _, some _, _ => PMF.pure none
  | j + 1, T, o, some c, v =>
      match p.command c with
      | .«local» d => d.bind fun x => run p j T o x.1 (v ++ x.2)
      | @Move.ask _ _ _ _ _ _ i code k =>
          match T with
          | 0 => PMF.pure none
          | t + 1 => run p j t o (k (code (o i))) v

/-- Increasing instruction fuel never loses the mass of a completed output. -/
theorem run_mono (T : ℕ) (o : I → A) (c : Option C) (v w : List V) :
    Monotone fun j => p.run j T o c v (some w) := by
  suffices h : ∀ j T c v, p.run j T o c v (some w) ≤ p.run (j + 1) T o c v (some w) by
    exact monotone_nat_of_le_succ (fun j => h j T c v)
  intro j
  induction j with
  | zero =>
      intro T c v
      cases c with
      | none => simp only [run, le_refl]
      | some c =>
          rw [run, PMF.pure_apply_of_ne _ _ (by simp)]
          exact zero_le
  | succ j ih =>
      intro T c v
      cases c with
      | none => simp only [run, le_refl]
      | some c =>
          simp only [run]
          cases p.command c with
          | «local» d =>
              simp only [PMF.bind_apply]
              exact tsum_le_tsum fun x => mul_le_mul_right (ih T x.1 (v ++ x.2)) _
          | ask i code k =>
              cases T with
              | zero => exact le_rfl
              | succ t => exact ih t (k (code (o i))) v

/-- The supremum over finite clocks counts only runs that halt. -/
def Wins (T : ℕ) (o : I → A) (w : List V) : Prop :=
  (2 : ℝ) / 3 ≤ sSup (Set.range fun j => (p.run j T o p.start [] (some w)).toReal)

theorem eventually_run_ge (T : ℕ) (o : I → A) (w : List V) (h : p.Wins T o w)
    (a : ℝ) (ha : a < 2 / 3) :
    ∀ᶠ j in Filter.atTop, a ≤ (p.run j T o p.start [] (some w)).toReal := by
  obtain ⟨_, ⟨j, rfl⟩, hj⟩ := exists_lt_of_lt_csSup (Set.range_nonempty _) (ha.trans_le h)
  refine Filter.eventually_atTop.2 ⟨j, fun n hn => hj.le.trans ?_⟩
  exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) (p.run_mono T o p.start [] w hn)

/-- Emit a block in order before running the continuation. -/
def writeBlock {T : ℕ} (k : Toss I A V T) : List V → Toss I A V T
  | [] => k
  | v :: vs => .write v (writeBlock k vs)

private theorem run_writeBlock {T : ℕ} (k : Toss I A V T) (b : List V)
    (o : I → A) (v : List V) :
    (writeBlock k b).run o v = k.run o (v ++ b) := by
  induction b generalizing v with
  | nil => simp [writeBlock]
  | cons x xs ih => simp [writeBlock, Toss.run, ih, List.append_assoc]

/-- Unroll a bounded number of instructions from any state. Timeout and
overquery become stops, so compilation can add mass to outputs. -/
def compileFrom (p : Clerk I A C V) : ℕ → (T : ℕ) → Option C → Toss I A V T
  | _, _, none => .stop
  | 0, _, some _ => .stop
  | j + 1, T, some c =>
      match p.command c with
      | .«local» d => .draw d fun x => writeBlock (compileFrom p j T x.1) x.2
      | @Move.ask _ _ _ _ _ _ i code k =>
          match T with
          | 0 => .stop
          | t + 1 => .ask i code fun b => compileFrom p j t (k b)

/-- Compile a clocked clerk to an adaptive tree with query cap `T`. -/
def compile (j T : ℕ) : Toss I A V T :=
  p.compileFrom j T p.start

/-- A completed clerk output has at least as much mass in the compiled tree. -/
theorem run_le_compileFrom (j T : ℕ) (o : I → A) (c : Option C) (v w : List V) :
    p.run j T o c v (some w) ≤ ((p.compileFrom j T c).run o v) w := by
  classical
  induction j generalizing T c v with
  | zero =>
      cases c with
      | none => by_cases h : w = v <;> simp [run, compileFrom, Toss.run, PMF.pure_apply, h]
      | some c =>
          rw [run, PMF.pure_apply_of_ne _ _ (by simp)]
          exact zero_le
  | succ j ih =>
      cases c with
      | none => by_cases h : w = v <;> simp [run, compileFrom, Toss.run, PMF.pure_apply, h]
      | some c =>
          simp only [run, compileFrom]
          cases p.command c with
          | «local» d =>
              simp only [Toss.run, PMF.bind_apply, run_writeBlock]
              exact tsum_le_tsum fun x => mul_le_mul_right (ih T x.1 (v ++ x.2)) _
          | ask i code k =>
              cases T with
              | zero =>
                  rw [PMF.pure_apply_of_ne _ _ (by simp)]
                  exact zero_le
              | succ t => exact ih t (k (code (o i))) v

theorem simulate (T : ℕ) (o : I → A) (w : List V) (h : p.Wins T o w) :
    ∀ a : ℝ, a < 2 / 3 → ∀ᶠ j in Filter.atTop, a ≤ (((p.compile j T).run o []) w).toReal := by
  intro a ha
  filter_upwards [p.eventually_run_ge T o w h a ha] with j hj
  exact hj.trans (ENNReal.toReal_mono (PMF.apply_ne_top _ _) (p.run_le_compileFrom j T o p.start [] w))

end Clerk
end PathPrinting.Hidden
