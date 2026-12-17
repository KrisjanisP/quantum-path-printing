module

public import PathPrinting.Paid

@[expose] public section
noncomputable section
namespace PathPrinting.Paid

open Confidence

variable {A B : Type}

/-- Abort at the cap; no claim is made about writes already performed. -/
def timeout (p : Paid A) (M : ℕ) : Paid (Option A) :=
  p.map fun x => if x.2 ≤ M then (some x.1, x.2) else (none, M)

theorem timeout_cap (p : Paid A) (M : ℕ) : Bound (timeout p M) M := by
  intro y hy
  obtain ⟨x, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
  simp only [timeout] at *
  split <;> simp_all

theorem Meets.timeout {p : Paid A} {P : A → Prop} {t δ : ℝ} {M : ℕ}
    (h : Meets p P t δ) (ht : t ≤ M) :
    Meets (Paid.timeout p M) (fun z => ∃ a, z = some a ∧ P a) t δ := by
  unfold Meets Paid.timeout miss
  rw [PMF.toOuterMeasure_map_apply]
  change miss p (fun x => (∃ a, (if x.2 ≤ M then (some x.1, x.2)
    else (none, M)).1 = some a ∧ P a) ∧
    (((if x.2 ≤ M then (some x.1, x.2) else (none, M)).2 : ℕ) : ℝ) ≤ t) ≤ δ
  apply (miss_mono ?_).trans h
  intro x hx
  have hxM : x.2 ≤ M := by exact_mod_cast (hx.2.trans ht)
  simp [hxM, hx.1, hx.2]

theorem timeout_seq (p : Paid A) (f : A → Paid B) (M : ℕ) :
    timeout (seq p f) M =
      (timeout p M).bind (fun x => match x.1 with
        | none => PMF.pure (none, M)
        | some a => (timeout (f a) (M-x.2)).map (fun b => (b.1, x.2+b.2))) := by
  unfold timeout seq
  rw [PMF.map_bind, PMF.bind_map]
  congr 1
  funext x
  by_cases hx : x.2 ≤ M
  · simp only [Function.comp_def, hx, ↓reduceIte]
    rw [PMF.map_comp, PMF.map_comp]
    congr 1
    funext y
    by_cases hy : y.2 ≤ M - x.2
    · have hxy : x.2 + y.2 ≤ M := by omega
      simp [hy, hxy]
    · have hxy : ¬ x.2 + y.2 ≤ M := by omega
      have heq : x.2 + (M - x.2) = M := by omega
      simp [hy, hxy, heq]
  · simp only [Function.comp_def, hx, ↓reduceIte]
    rw [PMF.map_comp]
    simp only [Function.comp_def]
    have hconst : (fun y : B × ℕ => if x.2 + y.2 ≤ M then
        (some y.1, x.2 + y.2) else (none, M)) = fun _ => (none, M) := by
      funext y
      have : ¬ x.2 + y.2 ≤ M := by omega
      simp [this]
    rw [hconst]
    exact PMF.map_const _ _

theorem timeout_send (p : Paid A) (g : A → B) (M : ℕ) :
    timeout (send p g) M = send (timeout p M) (Option.map g) := by
  unfold timeout send
  rw [PMF.map_comp, PMF.map_comp]
  congr 1
  funext x
  by_cases h : x.2 ≤ M <;> simp [h]

end PathPrinting.Paid
