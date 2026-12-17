module

public import PathPrinting.BudgetGrant

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Ten
open SimpleGraph Slots Schedule Balls Forest
open scoped GraphFlow

variable {V : Type} [Fintype V] {G : SimpleGraph V} {x y : V}
  {c : V → ℕ} {d : ℕ} {U θ X : ℝ}

/-- A proof-only, path-independent upper envelope. None of the profiles
or the infimum is supplied to the algorithm. -/
def comparisons (G : SimpleGraph V) (c : V → ℕ) (x y : V) (d : ℕ) (U θ : ℝ) : Set ℝ :=
  {v | ∃ f : V → ℝ, f x = 1 ∧ f y = 1 ∧ PathEnergy.energy G f ≤ θ/(4*(U*d)) ∧
      Real.sqrt (16*U*d*OnePin.normSq (weight c) f) = v}

def gauge (G : SimpleGraph V) (c : V → ℕ) (x y : V) (d : ℕ) (U θ : ℝ) :=
  sInf (comparisons G c x y d U θ)

theorem comparisons_nonempty (hu : 1 ≤ U) (ht : 0 < θ) :
    (comparisons G c x y d U θ).Nonempty := by
  have := zero_lt_one.trans_le hu
  exact ⟨_,fun _ => 1,rfl,rfl,by rw [PathEnergy.energy_one]; positivity,rfl⟩

theorem gauge_one (hc : Capacity G c) (hd : 0 < d) (hu : 1 ≤ U) (ht : 0 < θ) :
    1 ≤ gauge G c x y d U θ := by
  apply le_csInf (comparisons_nonempty hu ht)
  rintro _ ⟨f,hx,_,_,rfl⟩
  have hs : weight c x * (f x)^2 ≤ OnePin.normSq (weight c) f :=
    Finset.single_le_sum (f := fun v => weight c v * (f v)^2)
      (fun v _ => mul_nonneg (weight_nonneg c v) (sq_nonneg _)) (Finset.mem_univ _)
  rw [hx,one_pow,mul_one] at hs
  apply Real.le_sqrt_of_sq_le
  rw [one_pow]
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) hu) (by exact_mod_cast hd))
    ((hc.one x).trans hs)

theorem gauge_dominates (hu : 1 ≤ U) (ht : 0 < θ)
    (h : ∀ f : V → ℝ, f x = 1 → f y = 1 → PathEnergy.energy G f ≤ θ/(4*(U*d)) →
      X^2 ≤ 16*U*d*OnePin.normSq (weight c) f) :
    X ≤ gauge G c x y d U θ := by
  apply le_csInf (comparisons_nonempty hu ht)
  rintro _ ⟨f,hx,hy,he,rfl⟩
  exact Real.le_sqrt_of_sq_le (h f hx hy he)

/-- To get a ball profile for the envelope, a single feasible meter
suffices. Use exact expectations at scale d solely as a witness. -/
theorem exists_meter (hc : Capacity G c) (hd : 0 < d) (hu : 1 ≤ U)
    (ht : 0 < θ) (ht' : θ ≤ 1/100) :
    ∃ Z, Meter G (weight c) x y d U θ Z := by
  obtain ⟨P,hP,_,_,hθ,_,hcap,_⟩ := fixed_precision ht ht' (by norm_num : (0:ℝ) < 1)
    (by norm_num : (0:ℝ) < 1) 0 0 0 0 (4*d*OnePin.mass (weight c))
  let A := pair G c x y d
  let est := A.probeQ P.clocks d
  have hacc (j : Index P.clocks) : |est j - A.probeQ P.clocks d j| ≤ P.θ/4 := by
    simp only [est,sub_self,abs_zero,hθ]
    positivity
  obtain ⟨i,hi,hplus,_⟩ := A.probe_success P.clocks P.bits (weight c) (fun _ => 1) d P.θ est
    (by exact_mod_cast hd) hP.pos (weight_nonneg _)
    (hc.valid le_rfl _ _ hd) (Search.net_ok G) rfl rfl
    (by rw [PathEnergy.energy_one,hθ]; positivity)
    (by rw [OnePin.norm_one,mul_comm P.θ]; exact (div_le_iff₀ hP.pos).mp hcap) hacc
  rw [← hθ]
  exact ⟨_,measured_meter hc hd le_rfl (le_mul_of_one_le_left (Nat.cast_nonneg _) hu)
    hP hi hacc hplus⟩

theorem gauge_meter (hc : Capacity G c) (hd : 0 < d) (hu : 1 ≤ U)
    (ht : 0 < θ) (ht' : θ ≤ 1/100) :
    Meter G (weight c) x y d U θ (gauge G c x y d U θ) := by
  obtain ⟨Z,hZ⟩ := exists_meter (x := x) (y := y) hc hd hu ht ht'
  have hl := gauge_dominates hu ht hZ.upper
  obtain ⟨q,hq,hball,he,hm⟩ := hZ.parent
  have hg := hZ.positive.trans_le hl
  refine ⟨hg,⟨q,hq,hball,he,hm.trans ?_⟩,?_⟩
  · have := hZ.positive
    gcongr
  · intro f hx hy hf
    have hbd : BddBelow (comparisons G c x y d U θ) := by
      refine ⟨0,?_⟩
      rintro _ ⟨g,_,_,_,rfl⟩
      exact Real.sqrt_nonneg _
    have hle : gauge G c x y d U θ ≤ Real.sqrt (16*U*d*OnePin.normSq (weight c) f) :=
      csInf_le hbd ⟨f,hx,hy,hf,rfl⟩
    have := OnePin.norm_nonneg _ f (weight_nonneg c)
    have := zero_lt_one.trans_le hu
    exact (pow_le_pow_left₀ hg.le hle 2).trans_eq (Real.sq_sqrt (by positivity))

end PathPrinting.Electrical.Ten
