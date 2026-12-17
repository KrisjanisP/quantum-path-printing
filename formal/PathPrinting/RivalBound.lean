module

public import PathPrinting.RivalCost
public import PathPrinting.RivalTree
public import PathPrinting.QueryTrace
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

@[expose] public section
noncomputable section
namespace PathPrinting.Hidden
open Adversary

variable {T : ℕ} {I A R : Type}

/-- A random tape chooses a deterministic bounded adaptive tree. -/
def Wins (d : PMF (Tree I A R T)) (oracle : I → A) (r : R) : Prop :=
  (2:ℝ)/3 ≤ ((d.map fun t => t.run oracle) r).toReal

private theorem win_eq (d : PMF (Tree I A R T)) (oracle : I → A) (r : R) :
    ((d.map fun t => t.run oracle) r).toReal =
      ∑' t, (d t).toReal * win (t.run oracle) r := by
  classical
  rw [PMF.map_apply,ENNReal.tsum_toReal_eq]
  · congr 1
    funext t
    by_cases h : t.run oracle = r
    · simp [h,win]
    · simp [h,Ne.symm h,win]
  · intro t
    split
    · exact d.apply_ne_top _
    · simp

theorem average {X : Type} [Fintype X] (d : PMF (Tree I A R T)) (o : X → I → A)
    (ans : X → R) (h : ∀ x, Wins d (o x) (ans x)) :
    (Fintype.card X : ℝ) * (2/3) ≤ ∑' t, (d t).toReal * ∑ x, win (t.run (o x)) (ans x) := by
  classical
  have hs : Summable fun t => (d t).toReal :=
    ENNReal.summable_toReal (by rw [d.tsum_coe]; simp)
  have ha (x : X) (_ : x ∈ Finset.univ) :
      Summable fun t => (d t).toReal * win (t.run (o x)) (ans x) := by
    refine hs.of_nonneg_of_le (fun t => ?_) (fun t => ?_)
    all_goals unfold win; split <;> simp
  simp_rw [Finset.mul_sum]
  rw [Summable.tsum_finsetSum ha]
  calc
    _ = ∑ _x : X, (2:ℝ)/3 := by simp
    _ ≤ _ := Finset.sum_le_sum fun x _ => (h x).trans_eq (win_eq d (o x) (ans x))

variable {X : Type} [Fintype X] [Nonempty X]

/-- Average the deterministic success bound over arbitrary distributions
on bounded adaptive trees, including those with infinite support. -/
theorem Tree.randomized (O : X → I → A) (answer : X → R) (a L : ℝ) (ha : 0 ≤ a)
    (htotal : ∀ t : Tree I A R T, 2*a*(∑ x, win (t.run (O x)) (answer x)) ≤
      (Fintype.card X:ℝ)*(a+2*T*L))
    (d : PMF (Tree I A R T)) (h : ∀ x, Wins d (O x) (answer x)) : a ≤ 6*T*L := by
  have hs : Summable fun t => (d t).toReal :=
    ENNReal.summable_toReal (by rw [d.tsum_coe]; simp)
  have ht : ∑' t, (d t).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq (PMF.apply_ne_top d),d.tsum_coe,ENNReal.toReal_one]
  let C := (Fintype.card X : ℝ)*(a+2*T*L)
  have hu : 2*a*((Fintype.card X:ℝ)*(2/3)) ≤ C := by
    apply (mul_le_mul_of_nonneg_left (average d O answer h) (by positivity :
      0 ≤ 2*a)).trans
    rw [← tsum_mul_left]
    have cmp (t : Tree I A R T) :
        2*a * ((d t).toReal * ∑ x, win (t.run (O x)) (answer x)) ≤ (d t).toReal*C := by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (htotal t) ENNReal.toReal_nonneg
    have hl := (hs.mul_right C).of_nonneg_of_le (fun t => by
      have : 0 ≤ ∑ x, win (t.run (O x)) (answer x) :=
        Finset.sum_nonneg fun x _ => by unfold win; split <;> norm_num
      positivity) cmp
    exact (hl.tsum_le_tsum cmp (hs.mul_right C)).trans (by rw [tsum_mul_right,ht,one_mul])
  unfold C at hu
  apply le_of_mul_le_mul_left _ (by exact_mod_cast Fintype.card_pos : (0:ℝ) < Fintype.card X)
  linarith

variable {H J : Type} [Fintype I] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup J] [InnerProductSpace ℂ J]

/-- The common query circuit is chosen before the input. The test only
needs to distinguish the two correct answers, which can vary by pair. -/
theorem tariff_bound {D : Type} [Fintype D] [Nonempty D] {O : X → I → A}
    {e : X × D ≃ X × D} {fee : X × D → I → ℝ} {L : ℝ} {b : ℕ}
    (f : Tariff O e fee L b) (hb : 0 < b) (answer : X → R)
    (hne : ∀ z, answer z.1 ≠ answer (e z).1) (c : Circuit I A H J R)
    (h : ∀ x, c.Wins T (O x) (answer x)) :
    (Fintype.card D:ℝ)*Real.sqrt b ≤ 36*T*L := by
  have hd : (0:ℝ) < Fintype.card D := by exact_mod_cast Fintype.card_pos
  have hw : (0:ℝ) < Fintype.card (X × D) := by exact_mod_cast Fintype.card_pos
  have hh := c.lower (fun _ => (Fintype.card (X × D):ℝ)⁻¹)
    (fun z : X × D => O z.1) (fun z => O (e z).1)
    (fun z => answer z.1) (fun z => answer (e z).1) T (L/((Fintype.card D:ℝ)*Real.sqrt b))
    (fun z => by positivity) (by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_inv_cancel₀ hw.ne']) hne
    (fun z => h z.1) (fun z => h (e z).1)
    (fun t _ => f.mean_cost hb (fun k x => c.state k (O x)) t (fun x => c.normalized _ _))
  have he : (1:ℝ)/18 ≤ 1 - 2*Real.sqrt 2/3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have ht := he.trans hh
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)] at ht
  linarith

end PathPrinting.Hidden
