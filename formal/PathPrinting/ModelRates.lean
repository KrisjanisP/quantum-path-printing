module

public import PathPrinting.LivePower

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

open SimpleGraph Terminal
variable {V : Type} [Fintype V] {G : SimpleGraph V} {s t : V} {K : ℕ}

def slotCapacity (D : ℕ) := 2^Nat.clog 2 D

theorem slotCapacity_bounds {D : ℕ} (h : 0 < D) :
    D ≤ slotCapacity D ∧ slotCapacity D ≤ 2*D := by
  have hl := Nat.le_pow_clog (by decide : 1 < 2) D
  have hu := (Hash.width_spec _ D h hl).2
  exact ⟨hl, by simpa [Hash.widthExp,slotCapacity] using hu.le⟩

def slotProgram (hr : G.Reachable s t) (a D K : ℕ) :=
  onlineProgram hr a (fun _ => slotCapacity D) K (2*D*Fintype.card V)

def logPrice (n : ℕ) : ℝ := 10^45 * (4*(Nat.clog 2 n:ℝ))^72

def slotPrice (n D d : ℕ) := logPrice n * Real.sqrt (2*(D:ℝ)*d*n)

/-- D is a uniform bound on the number of logical ports. The output
and power price are joint, and the second cost applies even on failure. -/
theorem slot_power (hG : G.IsAcyclic) (hr : G.Reachable s t) (hne : s ≠ t)
    (D : ℕ) (hd : 0 < D) (hD : D ≤ Fintype.card V) (hp : ∀ v, ports G v ≤ D)
    (a : ℕ) (ha : a+22 ≤ Nat.clog 2 (Fintype.card V)) (hk : G.dist s t ≤ K) :
    let n := Fintype.card V
    let law := slotProgram hr a D K
    Paid.Meets law (ShortestOutput G s t) (slotPrice n D (G.dist s t)) (1/(n:ℝ)^a) ∧
      ∀ y ∈ law.support, (y.2:ℝ) ≤ slotPrice n D K + 1 := by
  intro n law
  let c := fun _ : V => slotCapacity D
  have hn : 1 ≤ Nat.clog 2 n := by unfold n; omega
  obtain ⟨hl,hu⟩ := slotCapacity_bounds hd
  have hw : ∑ v, c v ≤ 2*D*n := by
    simp only [c,Finset.sum_const,Finset.card_univ,smul_eq_mul]
    rw [mul_comm]
    exact Nat.mul_le_mul_right _ hu
  have ht : ∑ v, c v ≤ 2*n^2 := by
    rw [sq,← mul_assoc]
    exact hw.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hD))
  have hm : volume G s c ≤ 2*D*n :=
    (Finset.sum_le_sum_of_subset (Finset.subset_univ (zone G s))).trans hw
  obtain ⟨hcap,hgood⟩ := online_power hG hr hne c (fun _ => hd.trans_le hl)
    (fun v => (hp v).trans hl) ht a ha hk hm
  have he (d : ℕ) : (d:ℝ)*((2*D*n:ℕ):ℝ) = 2*(D:ℝ)*d*n := by push_cast; ring
  constructor
  · refine hgood.weaken (fun _ hz => hz) ?_ le_rfl
    rw [slotPrice,← he]
    exact mul_le_mul (powerRate_le n hn)
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) (Nat.cast_nonneg _)))
      (Real.sqrt_nonneg _) ((powerRate_nonneg n).trans (powerRate_le n hn))
  · intro y hy
    rw [slotPrice,← he]
    exact (Nat.cast_le.mpr (hcap y hy)).trans (powerCutoff_le n K _ hn)

theorem list_price (n D d : ℕ) :
    slotPrice n D d = logPrice n * Real.sqrt (2*(D:ℝ)) * Real.sqrt ((n:ℝ)*d) := by
  rw [slotPrice, mul_assoc (logPrice n), ← Real.sqrt_mul (by positivity)]
  congr 2
  ring

theorem matrix_price (n d : ℕ) :
    slotPrice n n d = logPrice n * Real.sqrt 2 * n * Real.sqrt d := by
  rw [list_price,Real.sqrt_mul (by norm_num),Real.sqrt_mul (Nat.cast_nonneg _)]
  have h := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) n)
  calc
    _ = logPrice n * Real.sqrt 2 * (Real.sqrt n * Real.sqrt n) * Real.sqrt d := by ring
    _ = _ := by rw [h]

theorem matrix_power (hG : G.IsAcyclic) (hr : G.Reachable s t) (hne : s ≠ t)
    (a : ℕ) (ha : a+22 ≤ Nat.clog 2 (Fintype.card V)) (hk : G.dist s t ≤ K) :
    let n := Fintype.card V
    let law := slotProgram hr a n K
    Paid.Meets law (ShortestOutput G s t)
      (logPrice n * Real.sqrt 2 * n * Real.sqrt (G.dist s t)) (1/(n:ℝ)^a) ∧
      ∀ y ∈ law.support, (y.2:ℝ) ≤ logPrice n * Real.sqrt 2 * n * Real.sqrt K + 1 := by
  have hn := Fintype.card_pos_iff.mpr (show Nonempty V from ⟨s⟩)
  simpa only [matrix_price] using slot_power hG hr hne _ hn le_rfl (ports_le G) a ha hk

end PathPrinting.Forest
