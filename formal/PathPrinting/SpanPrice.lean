module

public import PathPrinting.SpanTree
public import PathPrinting.ReverseModel

@[expose] public section
noncomputable section
namespace PathPrinting.Hidden.Span
open Parity Physical
variable {r u n : ℕ}

abbrev Choice (r : ℕ) := Fin r × Fin r

def rival (z : Pair r × Choice r) : Pair r × Choice r :=
  ((other z.1.1 z.2.1,other z.1.2 z.2.2),z.1.1.2,z.1.2.2)

theorem twice : Function.Involutive (rival (r := r)) := by
  rintro ⟨⟨⟨s,a⟩,t,b⟩,c,d⟩
  simp [rival,other]

def flip (r : ℕ) := (twice (r := r)).toPerm rival

def cross (x : Pair r) (v w : Point r u n) :=
  v = hub false (Rail.leaf x.1) ∧ w = hub true (Rail.leaf x.2)

def hits (x : Pair r) (v w : Point r u n) := cross x v w ∨ cross x w v

theorem hits_unique {x y : Pair r} {v w : Point r u n} (hx : hits x v w) (hy : hits y v w) :
    x = y := by
  rcases hx with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases hy with h|h <;>
    simp [cross,hub] at h <;> exact Prod.ext (Rail.leaf_inj h.1) (Rail.leaf_inj h.2)

theorem same {x y : Pair r} {v w : Point r u n} (h : ¬ hits x v w) (ha : (graph x).Adj v w) :
    (graph y).Adj v w := by
  have tr {v w : Point r u n} (hv : ¬ cross x v w) (he : Link x v w) : Link y v w := by
    cases he with
    | fork s i j hj hh => exact .fork s i j hj hh
    | bridge => exact (hv ⟨rfl,rfl⟩).elim
    | base hr hu => exact .base hr hu
    | step i j he => exact .step i j he
  exact adj.mpr ((adj.mp ha).imp (tr (fun he => h (.inl he))) (tr (fun he => h (.inr he))))

variable (f : Point r u n ≃ Fin n)

def display (x : Pair r) := SimpleGraph.comap f.symm (graph x)
def oracle (x : Pair r) := matrixRaw (display f x)

open Classical in
def fee (z : Pair r × Choice r) (i : Fin n × Fin n) : ℝ :=
  if hits (rival z).1 (f.symm i.1) (f.symm i.2) then 1 else 0

theorem nonneg (z : Pair r × Choice r) (i : Fin n × Fin n) : 0 ≤ fee f z i := by
  unfold fee
  split <;> norm_num

/-- For each address, charge only the rival whose new bridge it queries. -/
theorem fee_sum (x : Pair r) (i : Fin n × Fin n) : ∑ d, fee f (x,d) i ≤ 1 := by
  classical
  unfold fee
  rw [Finset.sum_boole]
  have hh : (Finset.univ.filter (fun d => hits (rival (x,d)).1 (f.symm i.1) (f.symm i.2))).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun a ha b hb => ?_
    have he := hits_unique (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
    exact congrArg (fun w : Pair r => (w.1.2,w.2.2)) he
  exact_mod_cast hh

theorem charge (z : Pair r × Choice r) (i : Fin n × Fin n)
    (h : oracle f z.1 i ≠ oracle f (flip r z).1 i) :
    1 ≤ fee f z i + fee f (flip r z) i := by
  by_cases ha : hits (rival z).1 (f.symm i.1) (f.symm i.2)
  · exact le_add_of_le_of_nonneg (by simp [fee,ha]) (nonneg _ _ _)
  by_cases hb : hits z.1 (f.symm i.1) (f.symm i.2)
  · have he : rival (flip r z) = z := twice z
    exact le_add_of_nonneg_of_le (nonneg _ _ _) (by simp [fee,he,hb])
  have he : (display f z.1).Adj i.1 i.2 ↔ (display f (flip r z).1).Adj i.1 i.2 :=
    ⟨same hb,same ha⟩
  exfalso
  apply h
  funext j
  rw [Subsingleton.elim j 0,Bool.eq_iff_iff]
  exact (matrixRaw_eq _ i.1 i.2).trans (he.trans (matrixRaw_eq _ i.1 i.2).symm)

end PathPrinting.Hidden.Span
