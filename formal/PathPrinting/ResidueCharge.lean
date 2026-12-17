module

public import PathPrinting.BandProfile

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical

/-- Partition centers into residue classes. Within a class the closed
radius-DB intervals are disjoint, even for integral 2DB. -/
theorem residue_charge (I : Finset ℕ) {D B ξ S : ℝ} (hd : 0 ≤ D) (hb : 1 ≤ B)
    (hs : 0 ≤ S) (h : ∀ T : Finset ℕ, T ⊆ I →
      (∀ i ∈ T, ∀ j ∈ T, i ≠ j → 2*D*B < |(i:ℝ)-j|) → T.card * (ξ*B) ≤ S) :
    (I.card:ℝ)*ξ ≤ (2*D+1)*S := by
  let m := ⌊2*D*B⌋₊+1
  have hm : 0 < m := by dsimp [m]; omega
  have hmreal : 2*D*B < (m : ℝ) := by
    simpa [m, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (2*D*B)
  have sep : ∀ i j : ℕ, i % m = j % m → i ≠ j → 2*D*B < |(i:ℝ)-j| := by
    intro i j heq hne
    have hi := Nat.mod_add_div i m
    have hj := Nat.mod_add_div j m
    have hq : i / m ≠ j / m := by intro he; rw [he] at hi; omega
    rcases lt_or_gt_of_ne hq with hlt | hgt
    · have hq' : i / m + 1 ≤ j / m := hlt
      have hp : m * (i / m + 1) ≤ m * (j / m) := Nat.mul_le_mul_left m hq'
      have hn : i + m ≤ j := by nlinarith
      have hr : (i : ℝ) + m ≤ j := by exact_mod_cast hn
      rw [abs_of_nonpos (by linarith : (i:ℝ) - j ≤ 0)]
      linarith
    · have hq' : j / m + 1 ≤ i / m := hgt
      have hp : m * (j / m + 1) ≤ m * (i / m) := Nat.mul_le_mul_left m hq'
      have hn : j + m ≤ i := by nlinarith
      have hr : (j : ℝ) + m ≤ i := by exact_mod_cast hn
      rw [abs_of_nonneg (by linarith : 0 ≤ (i:ℝ) - j)]
      linarith
  have hf : ∀ r ∈ Finset.range m, ((I.filter (fun i => i % m = r)).card : ℝ) * (ξ*B) ≤ S := by
    intro r hr
    apply h
    · exact Finset.filter_subset _ _
    · intro i hi j hj hij
      apply sep i j _ hij
      exact (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm
  have hsum : ∑ r ∈ Finset.range m, ((I.filter (fun i => i % m = r)).card : ℝ) *
      (ξ*B) ≤ (m : ℝ)*S := by
    calc
      _ ≤ ∑ _r ∈ Finset.range m, S := Finset.sum_le_sum hf
      _ = (m : ℝ)*S := by simp
  have heq : ∑ r ∈ Finset.range m, ((I.filter (fun i => i % m = r)).card : ℝ) *
      (ξ*B) = (I.card : ℝ)*(ξ*B) := by
    simpa using (Finset.sum_fiberwise_of_maps_to (s := I) (t := Finset.range m)
      (g := fun i : ℕ => i % m) (fun i _ => Finset.mem_range.mpr (Nat.mod_lt i hm))
      (fun _ => ξ*B))
  rw [heq] at hsum
  have hmle : (m : ℝ) ≤ 2*D*B+1 := by
    have h0 : 0 ≤ 2*D*B := by positivity
    have := Nat.floor_le h0
    simpa [m, Nat.cast_add, Nat.cast_one] using add_le_add_right this (1 : ℝ)
  have hbound : (m : ℝ)*S ≤ (2*D*B+1)*S := mul_le_mul_of_nonneg_right hmle hs
  have hB : 0 < B := by linarith
  have : (I.card : ℝ) * ξ * B ≤ (2*D+1)*S*B := by nlinarith
  nlinarith

end PathPrinting.Electrical
