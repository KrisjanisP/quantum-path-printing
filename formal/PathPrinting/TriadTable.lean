module

public import PathPrinting.TriadRing

@[expose] public section
namespace PathPrinting.Blocks.Triad

variable {k : ℕ}

def column (y : Vector k) (i : Fin (rank k)) : Vector k :=
  ∑ j : Fin (rank k), y j • term k (i.val+j.val)

def product (x y : Vector k) : Vector k :=
  ∑ i : Fin (rank k), x i • column y i

theorem expand (x : F k) :
    ∑ i : Fin (rank k), coords k x i • root k ^ i.val = x := by
  simp only [← powers_eq,coords,Module.Basis.equivFun_apply,Module.Basis.sum_repr]

theorem column_eq (y : F k) (i : Fin (rank k)) :
    column (coords k y) i = coords k (root k ^ i.val * y) := by
  conv_rhs => rw [← expand y,Finset.mul_sum,map_sum]
  simp only [column,mul_smul_comm,map_smul,← pow_add,coords_pow]

theorem product_eq (x y : F k) :
    product (coords k x) (coords k y) = coords k (x*y) := by
  conv_rhs => rw [← expand x,Finset.sum_mul,map_sum]
  simp only [product,smul_mul_assoc,map_smul,column_eq]

def unit (k : ℕ) := delta k 0

theorem unit_eq (k : ℕ) : unit k = coords k 1 := by
  simpa only [unit,pow_zero] using (coords_low k 0 (rank_pos k)).symm

/-- Retain each intermediate power as a row of bits. Iterating
functions directly would recompute earlier coordinates at each tap. -/
abbrev Row (k : ℕ) := _root_.Vector (ZMod 2) (rank k)

def fetch (x : Row k) : Vector k := fun i => x[i.val]

def store (x : Vector k) : Row k := _root_.Vector.ofFn x

theorem fetch_store (x : Vector k) : fetch (store x) = x := by
  funext i
  simp [fetch,store]

def squares (x : Vector k) : ℕ → Row k
  | 0 => store x
  | i+1 => let y := fetch (squares x i); store (product y y)

def square (x : Vector k) (i : ℕ) := fetch (squares x i)

theorem square_eq (x : F k) (i : ℕ) :
    square (coords k x) i = coords k (x^(2^i)) := by
  induction i with
  | zero => simp [square,squares,fetch_store]
  | succ i ih =>
    rw [square,squares,fetch_store,← square,ih,product_eq,pow_succ,pow_mul,pow_two]

/-- For a nonzero y, accumulate y², y⁴, ..., y^(2^(r-1)).
The exponent sum is 2^r-2, so the final word encodes its inverse. -/
def back (y : Vector k) : ℕ → Row k
  | 0 => store (unit k)
  | i+1 => store (product (fetch (back y i)) (square y (i+1)))

theorem back_eq (y : F k) (i : ℕ) :
    fetch (back (coords k y) i) = coords k (y^(2^(i+1)-2)) := by
  induction i with
  | zero => simp [back,fetch_store,unit_eq]
  | succ i ih =>
    have hl : 2 ≤ 2^(i+1) := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_left 1 i)
    rw [back,fetch_store,ih,square_eq,product_eq,← pow_add,pow_succ _ (i+1)]
    congr 2
    omega

def inverse (y : Vector k) := fetch (back y (rank k-1))

theorem inverse_eq (y : F k) (hy : y ≠ 0) :
    inverse (coords k y) = coords k y⁻¹ := by
  let _ : Fintype (F k) := Fintype.ofEquiv _ (pack k)
  have hcard : Fintype.card (F k) = 2^rank k := by
    rw [← Fintype.card_congr (pack k),Fintype.card_pi_const,Fintype.card_bool]
  rw [inverse,back_eq,Nat.sub_add_cancel (rank_pos k)]
  have hl : 2 ≤ 2^rank k := Nat.pow_le_pow_right (by decide : 0 < 2) (rank_pos k)
  congr 1
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_succ,show 2^rank k-2+1 = 2^rank k-1 by omega,← hcard]
  exact FiniteField.pow_card_sub_one_eq_one _ hy

end PathPrinting.Blocks.Triad
