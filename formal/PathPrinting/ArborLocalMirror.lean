module

public import PathPrinting.ArborRoom
public import PathPrinting.ArborFoldCheck

@[expose] public section
noncomputable section
namespace PathPrinting.Physical.Halo
open Comparison

variable {p q : ℕ}

abbrev Aisle (p q : ℕ) := Bool × Fin (2^(p+q))

def short (p q : ℕ) (j : Fin (2^(p+q))) :=
  indexBits p (fun i => j.val.testBit i.val)

theorem short_pad (q : ℕ) (i : Fin (2^p)) : short p q (pad q i) = i :=
  indexBits_digits p i

/-- The full-slot range test in the short branch depends only on the high
bits. The p Hadamards change only the low bits. The long branch uses all p+q. -/
def rotate (p q : ℕ) (x : Aisle p q → ℝ) : Aisle p q → ℝ
  | (true,j) => serialH (p+q) (fun k => x (true,k)) j
  | (false,j) =>
    if (below (p+q) (2^p)).bit j then
      serialH p (fun k => x (false,pad q k)) (short p q j)
    else x (false,j)

theorem rotate_on (x : Aisle p q → ℝ) :
    rotate p q x ∘ seats p q = Physical.sweep (x ∘ seats p q) := by
  funext i
  cases i with
  | inl j =>
    have h : 2^p ≤ 2^(p+q) := Nat.pow_le_pow_right (by decide) (by omega)
    simp only [Function.comp_apply,seats,rotate,below_bit h,short_pad,
      show (pad q j).val < 2^p from j.isLt,decide_true,ite_true]
    rfl
  | inr j => rfl

theorem rotate_off (x : Aisle p q → ℝ) (j : Fin (2^(p+q))) (hj : 2^p ≤ j.val) :
    rotate p q x (false,j) = x (false,j) := by
  rw [rotate,below_bit (Nat.pow_le_pow_right (by decide) (by omega : p ≤ p+q))]
  simp [Nat.not_lt.mpr hj]

theorem rotate_twice (x : Aisle p q → ℝ) : rotate p q (rotate p q x) = x := by
  have hr : Physical.sweep (Physical.sweep (x ∘ seats p q)) = x ∘ seats p q := by
    funext j
    cases j with
    | inl i => exact congrFun (serialH_twice p (fun k => x (seats p q (.inl k)))) i
    | inr i => exact congrFun (serialH_twice (p+q) (fun k => x (seats p q (.inr k)))) i
  funext z
  rcases seats_or z with ⟨i,rfl⟩ | ⟨hz,hj⟩
  · exact congrFun ((rotate_on (rotate p q x)).trans (by rw [rotate_on,hr])) i
  · rcases z with ⟨b,j⟩
    change b = false at hz
    subst b
    rw [rotate_off _ _ hj,rotate_off _ _ hj]

/-- The enable and the zero test are invariant under the branch toggle. -/
def middle (p q : ℕ) (go : Bool) (x : Aisle p q → ℝ) (z : Aisle p q) : ℝ :=
  if go && (empty (p+q)).bit z.2 then -x (!z.1,z.2) else x z

theorem middle_on (x : Aisle p q → ℝ) :
    middle p q true x ∘ seats p q = flipZeros (x ∘ seats p q) := by
  funext j
  cases j with
  | inl i =>
    have hi : pad q i = 0 ↔ i = 0 := by
      rw [Fin.ext_iff,Fin.ext_iff (a := i)]
      rfl
    by_cases h : i = 0 <;> simp [middle,seats,flipZeros,empty_bit,hi,h,pad_zero]
  | inr i =>
    by_cases h : i = 0 <;> simp [middle,seats,flipZeros,empty_bit,h,pad_zero]

def reflect (p q : ℕ) (go : Bool) (x : Aisle p q → ℝ) :=
  rotate p q (middle p q go (rotate p q x))

theorem reflect_on (x : Aisle p q → ℝ) :
    reflect p q true x ∘ seats p q = mirror (x ∘ seats p q) := by
  rw [reflect,rotate_on,middle_on,rotate_on,mirror]

theorem reflect_bypass (x : Aisle p q → ℝ) : reflect p q false x = x := by
  have h : middle p q false (rotate p q x) = rotate p q x := by
    funext z
    simp [middle]
  rw [reflect,h,rotate_twice]

theorem reflect_off (go : Bool) (x : Aisle p q → ℝ) (j : Fin (2^(p+q))) (hj : 2^p ≤ j.val) :
    reflect p q go x (false,j) = x (false,j) := by
  have hn : j ≠ 0 := by
    have : 0 < 2^p := Nat.two_pow_pos _
    exact fun h => by rw [h] at hj; simp at hj
  rw [reflect,rotate_off _ _ hj,middle]
  simp [empty_bit,hn,rotate_off _ _ hj]

end PathPrinting.Physical.Halo
