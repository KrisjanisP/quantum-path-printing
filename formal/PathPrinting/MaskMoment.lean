module

public import PathPrinting.MaskSingle
public import PathPrinting.MaskTuples
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Thin
open Finset

variable {Ω I : Type} [Fintype Ω] [DecidableEq I] {X : Ω → I → ℝ} {p E : ℝ}

/-- E is the unnormalized discrepancy of *each* simultaneous set of
ones. The same seed need not give independent bits on distinct edges. -/
structure Moments (X : Ω → I → ℝ) (p E : ℝ) : Prop where
  bit : ∀ ω i, X ω i = 0 ∨ X ω i = 1
  rate : p ∈ Set.Icc (0:ℝ) 1
  pos : 0 ≤ E
  joint : ∀ s : Finset I,
    |(∑ ω, ∏ i ∈ s, X ω i) - (Fintype.card Ω : ℝ)*p^s.card| ≤ E

omit [DecidableEq I] in
theorem Moments.restrict (h : Moments X p E) (s : Finset I) :
    Moments (fun ω (i : ↥s) => X ω i) p E := by
  classical
  refine ⟨fun _ _ => h.bit _ _,h.rate,h.pos,fun t => ?_⟩
  have ht := h.joint (t.map (Function.Embedding.subtype (· ∈ s)))
  simpa only [prod_map,card_map,Function.Embedding.subtype_apply] using ht

/-- A balanced mask layer needs only a bound in terms of the number
of edges, not their expected count. Singleton tuples cost discrepancy;
the others factor through k labels. -/
theorem Moments.centered [Fintype I] (h : Moments X p E) (k : ℕ) :
    (∑ ω, ((∑ i, X ω i) - (Fintype.card I:ℝ)*p)^(2*k)) ≤
      (Fintype.card I:ℝ)^k * (k:ℝ)^(2*k) * Fintype.card Ω +
      (2*(Fintype.card I:ℝ))^(2*k) * E := by
  classical
  let bad : Set (Fin (2*k) → I) := {f | ¬ ∃ j, SingletonAt f j}
  let U := bad.toFinset
  have hc : U.card ≤ Fintype.card I ^ k * k ^ (2*k) := by
    rw [show U.card = bad.ncard from (Set.ncard_eq_toFinset_card' _).symm]
    exact tuples_le k I
  let term (f : Fin (2*k) → I) (ω : Ω) := ∏ j, (X ω (f j) - p)
  have ht (f : Fin (2*k) → I) :
      (∑ ω, term f ω) ≤ (if f ∈ U then (Fintype.card Ω:ℝ) else 0) + 2^(2*k)*E := by
    by_cases hf : f ∈ U
    · rw [ite_eq_left hf]
      apply le_add_of_le_of_nonneg _ (by have := h.pos; positivity)
      have h1 (ω : Ω) : term f ω ≤ 1 := by
        apply (le_abs_self _).trans
        unfold term
        rw [abs_prod]
        apply prod_le_one₀ (fun _ _ => abs_nonneg _)
        intro i _
        have := h.rate
        rcases h.bit ω (f i) with h'|h' <;> rw [h',abs_le] <;> constructor <;> linarith [this.1,this.2]
      simpa using sum_le_sum (s := univ) (fun ω _ => h1 ω)
    · rw [ite_eq_right hf,zero_add]
      obtain ⟨j,hj⟩ : ∃ j, SingletonAt f j := by simpa [U,bad] using hf
      apply (le_abs_self _).trans
      simpa only [term,card_univ,Fintype.card_fin] using
        single_le h.bit h.rate h.pos h.joint f univ j (mem_univ _) (fun i _ => hj i)
  have hexp (ω : Ω) : ((∑ i, X ω i) - (Fintype.card I:ℝ)*p)^(2*k) =
      ∑ f, term f ω := by
    simpa only [term,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ] using
      Fintype.sum_pow (fun i => X ω i - p) (2*k)
  simp_rw [hexp]
  rw [sum_comm]
  apply (sum_le_sum (fun f _ => ht f)).trans
  rw [sum_add_distrib,sum_ite_mem,univ_inter,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul,card_univ,Fintype.card_pi_const,Nat.cast_pow]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (Nat.cast_nonneg _)
  · rw [mul_pow]; exact le_of_eq (by ring)

omit [DecidableEq I] in
theorem Moments.interval (h : Moments X p E) (s : Finset I) (k : ℕ) :
    (∑ ω, ((∑ i ∈ s, X ω i) - (s.card:ℝ)*p)^(2*k)) ≤
      (s.card:ℝ)^k * (k:ℝ)^(2*k) * Fintype.card Ω + (2*(s.card:ℝ))^(2*k) * E := by
  classical
  simpa only [Fintype.card_coe,Finset.univ_eq_attach,Finset.sum_attach] using
    (h.restrict s).centered k

end PathPrinting.Blocks.Thin
