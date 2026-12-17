module

public import PathPrinting.GroverXor
public import PathPrinting.GroverMeter

@[expose] public section
noncomputable section
namespace PathPrinting.Grover.Router
open Paid Physical

variable {V A : Type} {n w : ℕ} (R : Router V A n w) (O : A → Word w)

/-- Measure the clean sector of the evolved state. It contains all
the amplitude, including when there are no marked indices. -/
def measure (hn : 0 < n) (f : V → Bool) (j : ℕ) : Paid (Fin n) := by
  let t := R.evolve O f j
  refine reserve (PMF.ofFintype (fun i => ENNReal.ofReal ((t.2 i (zero w))^2/n)) ?_) t.1
  simp only [t,evolve_eq,blank,↓reduceIte]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),← Finset.sum_div,
    vector_norm hn,div_self (by positivity : (n:ℝ) ≠ 0),ENNReal.ofReal_one]

variable (hn : 0 < n) (f : V → Bool)

theorem measure_eq (j : ℕ) :
    R.measure O hn f j = reserve (slot hn (R.marks O f) j) (2*j) := by
  have he : (R.evolve O f j).1 = 2*j := congrArg Prod.fst (R.evolve_eq O f j)
  unfold measure
  dsimp only
  rw [he]
  congr 1
  ext i
  simp only [slot, PMF.ofFintype_apply,evolve_eq,blank,↓reduceIte]

def verify (f : V → Bool) (i : Fin n) : Paid (Option (Fin n)) :=
  let t := R.fetch O i
  PMF.pure ((if t.1.any f then some i else none),t.2)

def sample (hn : 0 < n) (f : V → Bool) (j : ℕ) :=
  (R.measure O hn f j).seq (R.verify O f)

theorem sample_eq (j : ℕ) :
    R.sample O hn f j = reserve (checked hn (R.marks O f) j) (2*j+1) := by
  rw [sample,measure_eq]
  simp only [Paid.seq,reserve,PMF.bind_map,Function.comp_def,verify,fetch_eq,PMF.pure_map,
    checked,marks,PMF.map_comp]
  rfl

def variableLength (hn : 0 < n) (f : V → Bool) : Paid (Option (Fin n)) :=
  (slot (window_pos n) (fun _ => false) 0).bind fun j => R.sample O hn f j.val

def trial (hn : 0 < n) (f : V → Bool) :=
  fallback (R.sample O hn f 0) (R.variableLength O hn f)

theorem trial_eq :
    forget (R.trial O hn f) = attempt hn (R.marks O f) := by
  rw [trial,forget_fallback,sample_eq,forget_reserve,attempt]
  congr 1
  unfold variableLength forget randomLength
  rw [PMF.map_bind]
  congr 1
  funext j
  rw [sample_eq]
  exact forget_reserve _ _

theorem trial_bound :
    Bound (R.trial O hn f) (2*window n) := by
  rw [trial,sample_eq]
  have hu : Bound (R.variableLength O hn f) (2*window n-1) := by
    intro a ha
    obtain ⟨j,_,hj⟩ := (PMF.mem_support_bind_iff _ _ _).mp ha
    rw [sample_eq] at hj
    exact (reserve_bound _ _ a hj).trans (by omega)
  exact (fallback_bound (reserve_bound _ _) hu).weaken (by have := window_pos n; omega)

end PathPrinting.Grover.Router
