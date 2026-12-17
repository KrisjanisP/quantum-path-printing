module

public import PathPrinting.TriadBasis

@[expose] public section
namespace PathPrinting.Blocks.Triad
open Polynomial

instance binary (k : ℕ) : CharP (F k) 2 :=
  (Algebra.charP_iff (ZMod 2) (F k) 2).mp inferInstance

theorem trinomial (k : ℕ) :
    modulus k = 1 + X^span k + X^rank k := by
  rw [modulus,cyclotomic_prime_pow_eq_geom_sum Nat.prime_three]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
  rw [← pow_mul,rank,span,Nat.mul_comm 2]

theorem fold_eq (k : ℕ) : root k ^ rank k = 1 + root k ^ span k := by
  have h : AdjoinRoot.mk (modulus k) (1 + X^span k + X^rank k) = 0 := by
    rw [← trinomial,AdjoinRoot.mk_self]
  rw [map_add,map_add,map_one,map_pow,map_pow,AdjoinRoot.mk_X] at h
  exact (eq_neg_of_add_eq_zero_right h).trans (CharTwo.neg_eq _)

theorem period (k : ℕ) : root k ^ (3*span k) = 1 := by
  rw [show 3*span k = rank k + span k by unfold rank; omega,pow_add,fold_eq,
    add_mul,one_mul,← pow_add,← two_mul,← rank,fold_eq]
  rw [add_left_comm,CharTwo.add_self_eq_zero,add_zero]

theorem reduce (k p : ℕ) : root k ^ p = root k ^ (p % (3*span k)) := by
  calc
    _ = root k ^ (p % (3*span k) + (3*span k) * (p / (3*span k))) := by
        rw [Nat.mod_add_div]
    _ = _ := by rw [pow_add,pow_mul,period,one_pow,mul_one]

def delta (k i : ℕ) : Vector k := fun j => if i = j.val then 1 else 0

/-- In the last third of a period one monomial contributes two bits. -/
def term (k p : ℕ) : Vector k :=
  let t := p % (3*span k)
  if t < rank k then delta k t else delta k (t-rank k) + delta k (t-span k)

theorem coords_low (k p : ℕ) (hp : p < rank k) :
    coords k (root k ^ p) = delta k p := by
  let i : Fin (rank k) := ⟨p,hp⟩
  change coords k (root k ^ i.val) = _
  rw [← powers_eq]
  funext j
  simp only [coords,Module.Basis.equivFun_self,delta,Fin.ext_iff,i]

theorem coords_pow (k p : ℕ) : coords k (root k ^ p) = term k p := by
  rw [reduce,term]
  let t := p % (3*span k)
  have ht : t < 3*span k := Nat.mod_lt _ (by unfold span; positivity)
  by_cases hl : t < rank k
  · exact (coords_low k t hl).trans (ite_eq_left hl).symm
  have hr : rank k = 2*span k := rfl
  have he : root k ^ t = root k ^ (t-rank k) + root k ^ (t-span k) := by
    calc
      _ = root k ^ (t-rank k) * root k ^ rank k := by rw [← pow_add,Nat.sub_add_cancel (by omega)]
      _ = _ := by rw [fold_eq,mul_add,mul_one,← pow_add,show t-rank k + span k = t-span k by omega]
  rw [ite_eq_right hl,he,map_add,coords_low _ _ (by omega),coords_low _ _ (by omega)]

end PathPrinting.Blocks.Triad
