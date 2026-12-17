module

public import PathPrinting.FreshLimit
public import PathPrinting.LocalMass

@[expose] public section
noncomputable section
namespace PathPrinting
open Filter Topology

/-- A pointwise limit of masses on an injected set of halting outcomes
is a subprobability, even if some runs never halt. -/
theorem subprob_limit {X Y : Type} (p : ℕ → PMF Y) (e : X ↪ Y) (f : X → ℝ)
    (h : ∀ x, Tendsto (fun j => (p j (e x)).toReal) atTop (𝓝 (f x))) :
    0 ≤ f ∧ Summable f ∧ ∑' x, f x ≤ 1 := by
  have hn : 0 ≤ f := fun x => ge_of_tendsto (h x) (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
  have hb (s : Finset X) : ∑ x ∈ s, f x ≤ 1 := by
    apply le_of_tendsto (tendsto_finsetSum s fun x _ => h x)
    refine Eventually.of_forall fun j => ?_
    have hs : Summable (fun y => (p j y).toReal) :=
      ENNReal.summable_toReal (by rw [(p j).tsum_coe]; simp)
    have hu := hs.sum_le_tsum (s.map e) (fun _ _ => ENNReal.toReal_nonneg)
    rw [Finset.sum_map,← ENNReal.tsum_toReal_eq (p j).apply_ne_top,(p j).tsum_coe,
      ENNReal.toReal_one] at hu
    exact hu
  exact ⟨hn,summable_of_sum_le hn hb,Real.tsum_le_of_sum_le hn hb⟩

variable {I A H B C V : Type}

theorem Hidden.Clerk.mass (p : Hidden.Clerk I A C V) (T : ℕ) (o : I → A) :
    0 ≤ p.probability T o ∧ Summable (p.probability T o) ∧ ∑' w, p.probability T o w ≤ 1 :=
  subprob_limit (fun j => p.run j T o p.start []) Function.Embedding.some _ (p.tends T o)

theorem Deferred.Machine.mass [Fintype I] [Fintype B] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (m : Deferred.Machine I A H B C V) (T : ℕ) (o : I → A) :
    0 ≤ m.probability T o ∧ Summable (m.probability T o) ∧ ∑' w, m.probability T o w ≤ 1 := by
  let e : List V ↪ Option C × List V := ⟨fun w => (none,w),fun _ _ h => congrArg Prod.snd h⟩
  apply subprob_limit (fun j => (m.press j).terminal T o) e
  intro w
  have ht := m.tends T o w
  simp only [m.halt_eq] at ht
  exact ht

end PathPrinting
