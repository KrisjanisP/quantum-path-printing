module

public import PathPrinting.Monitor
public import PathPrinting.PermutationWalk
public import PathPrinting.Positions

@[expose] public section
noncomputable section
namespace PathPrinting.SeedWalk

open BadWalk MeasureTheory ProbabilityTheory

variable {S D : Type} [Fintype S] [Fintype D] [Nonempty S] [Nonempty D]
  (move : D → Equiv.Perm S)

/-- Observe before moving. The last label is unused. -/
def visit : {L : ℕ} → S → (Fin L → D) → Fin L → S
  | 0, _, _ => Fin.elim0
  | _+1, x, w => Fin.cons x (visit (move (w 0) x) (Fin.tail w))

def passes (B : Finset S) {L : ℕ} (b : Fin L → Bool) (x : S) (w : Fin L → D) :=
  ∀ i, b i = true → visit move x w i ∈ B

omit [Fintype S] [Fintype D] [Nonempty S] [Nonempty D] in
lemma passes_cons (B : Finset S) {n : ℕ} (b : Fin (n+1) → Bool) (x : S)
    (d : D) (w : Fin n → D) :
    passes move B b x (Fin.cons d w) ↔
      (b 0 = true → x ∈ B) ∧ passes move B (Fin.tail b) (move d x) w := by
  unfold passes
  rw [Fin.forall_fin_succ]
  simp [visit, Fin.tail_def]

variable {L : ℕ}

def indicatorOf (P : Prop) : ℝ := by classical exact if P then 1 else 0

omit [Fintype S] [Nonempty S] in
theorem monitor_avg (B : Finset S) (b : Fin L → Bool) (x : S) :
    avg (fun w : Fin L → D => indicatorOf (passes move B b x w)) =
      monitor B (transition move) (List.ofFn b) x := by
  classical
  induction L generalizing x with
  | zero =>
    simp only [passes, IsEmpty.forall_iff,indicatorOf,ite_true,avg_const,
      List.ofFn_zero, monitor, PiLp.toLp_apply]
  | succ n ih =>
    rw [avg_cons,List.ofFn_succ,monitor]
    have he (d : D) : avg (fun w : Fin n → D =>
        indicatorOf (passes move B b x (Fin.cons d w))) =
        if b 0 = true ∧ x ∉ B then 0
        else monitor B (transition move) (List.ofFn (Fin.tail b)) (move d x) := by
      rw [← ih]
      by_cases hx : x ∈ B <;> cases hb : b 0 <;>
        simp [indicatorOf,passes_cons,hb,hx,avg_const]
    simp only [he]
    cases hb : b 0 <;> by_cases hx : x ∈ B <;>
      simp [hx,transition_apply,avg_const,Fin.tail_def]

abbrev Word (S D : Type) (L : ℕ) := S × (Fin L → D)

def badPositions (B : Finset S) (w : Word S D L) : Finset (Fin L) := by
  classical
  exact Finset.univ.filter fun i => visit move w.1 w.2 i ∈ B

omit [Fintype S] [Fintype D] [Nonempty S] [Nonempty D] in
@[simp] lemma mem_badPositions (B : Finset S) (w : Word S D L) (i : Fin L) :
    i ∈ badPositions move B w ↔ visit move w.1 w.2 i ∈ B := by
  classical
  simp [badPositions]

variable [MeasurableSpace (Word S D L)] [MeasurableSingletonClass (Word S D L)]

theorem selected_probability (B : Finset S) (s : Finset (Fin L)) :
    (uniformOn (Set.univ : Set (Word S D L))).real {w | s ⊆ badPositions move B w} =
      avg (monitor B (transition move) (List.ofFn (selected s))) := by
  classical
  have he (w : Word S D L) : s ⊆ badPositions move B w ↔
      passes move B (selected s) w.1 w.2 := by
    simp [Finset.subset_iff, badPositions,passes,selected]
  rw [uniform_avg,avg_prod]
  refine congrArg avg (funext fun x => ?_)
  rw [← monitor_avg]
  apply congrArg avg
  funext w
  simp [he,indicatorOf]

end PathPrinting.SeedWalk
