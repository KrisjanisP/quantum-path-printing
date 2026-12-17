module

public import PathPrinting.StopPower
public import PathPrinting.FlatModels

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

open SimpleGraph Terminal
variable {V : Type} [Fintype V] {G : SimpleGraph V} {s t : V} {a : ℕ}

def ScaleBill (R : ScaleMachine V a) (G : SimpleGraph V) (s t : V)
    (D K : ℕ) (price : ℕ → ℝ) : Prop :=
  let n := Fintype.card V
  Flat.Safe R.next (limit n a K (2*D*n)) (scaleLoad R K (2*D*n))
      (powerCutoff n K (2*D*n)) ∧
    Paid.Meets (scaleRun R K (2*D*n))
      (Flat.OnTime (Printed G s t) (price (G.dist s t)) (startup n a))
      (price (G.dist s t)) (1/(n:ℝ)^a) ∧
    ∀ z ∈ (scaleRun R K (2*D*n)).support,
      (z.2:ℝ) ≤ price K + 1 ∧ z.1.2 ≤ 5*z.2 + startup n a

def ScalePrice (R : ScaleMachine V a) (G : SimpleGraph V) (s t : V)
    (D : ℕ) (price : ℕ → ℝ) : Prop :=
  let n := Fintype.card V
  ∀ K, G.dist s t ≤ K → K ≤ n → ScaleBill R G s t D K price

theorem slot_total (V : Type) [Fintype V] (hn : 0 < Fintype.card V) {D : ℕ} (hd : 0 < D) :
    0 < (∑ _ : V, slotCapacity D) ∧ (∑ _ : V, slotCapacity D) ≤ 2*D*Fintype.card V := by
  obtain ⟨hl,hu⟩ := slotCapacity_bounds hd
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul]
  rw [mul_comm (Fintype.card V)]
  exact ⟨Nat.mul_pos (hd.trans_le hl) hn,Nat.mul_le_mul_right _ hu⟩

theorem ScaleCompiled.slot_price {R : ScaleMachine V a} (hG : G.IsAcyclic)
    {hr : G.Reachable s t} (hne : s ≠ t)
    (D : ℕ) (hd : 0 < D) (hD : D ≤ Fintype.card V) (hp : ∀ v, ports G v ≤ D)
    (ha : a+22 ≤ Nat.clog 2 (Fintype.card V)) (hR : ScaleCompiled R hr (fun _ => slotCapacity D)) :
    ScalePrice R G s t D (slotPrice (Fintype.card V) D) := by
  let n := Fintype.card V
  let c := fun _ : V => slotCapacity D
  have hn : 1 ≤ Nat.clog 2 n := by unfold n; omega
  have hl := (slotCapacity_bounds hd).1
  have hw : ∑ v, c v ≤ 2*D*n := (slot_total V (hd.trans_le hD) hd).2
  have hM : 2*D*n ≤ 2*n^2 := by
    rw [sq,← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hD)
  have ht : ∑ v, c v ≤ 2*n^2 := hw.trans hM
  have hm : volume G s c ≤ 2*D*n :=
    (Finset.sum_le_sum_of_subset (Finset.subset_univ (zone G s))).trans hw
  have he (d : ℕ) : (d:ℝ)*((2*D*n:ℕ):ℝ) = 2*(D:ℝ)*d*n := by push_cast; ring
  intro K hk hk'
  have hf := hR.law hk' hM
  have hs := stopped_power hG hr hne c (fun _ => hd.trans_le hl)
    (fun v => (hp v).trans hl) ht a ha hk hm
  have hs' := hs.weaken (fun _ hz => hz) (show
      powerRate n * Real.sqrt ((G.dist s t:ℝ)*volume G s c) ≤
        slotPrice n D (G.dist s t) by
    rw [slotPrice,← he]
    exact mul_le_mul (powerRate_le n hn)
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) (Nat.cast_nonneg _)))
      (Real.sqrt_nonneg _) ((powerRate_nonneg n).trans (powerRate_le n hn))) le_rfl
  refine ⟨hf.1, ((hR.implements hk' hM).joint_iff le_rfl).mpr hs', ?_⟩
  intro z hz
  refine ⟨?_, (hf.2.2 z hz).2.1⟩
  rw [slotPrice,← he]
  exact (Nat.cast_le.mpr ((hf.2.2 z hz).1)).trans (powerCutoff_le n K _ hn)

theorem scale_guard_slots (hG : G.IsAcyclic) (hr : G.Reachable s t) (hne : s ≠ t)
    (D : ℕ) (hd : 0 < D) (hD : D ≤ Fintype.card V) (hp : ∀ v, ports G v ≤ D)
    (a : ℕ) (ha : a+22 ≤ Nat.clog 2 (Fintype.card V)) :
    let n := Fintype.card V
    ∃ (r : Dispatch V a) (e : ScaleKey V a), r.Realizes hr (fun _ => slotCapacity D) ∧
      ScaleCompiled (r.withScale e) hr (fun _ => slotCapacity D) ∧
      ScalePrice (r.withScale e) G s t D (slotPrice n D) := by
  obtain ⟨r,e,h,hR⟩ := scale_machine hr a (fun _ => slotCapacity D) (vertices_two hne) ha
  exact ⟨r,e,h,hR,hR.slot_price hG hne D hd hD hp ha⟩

theorem scale_guard_list (hG : G.IsAcyclic) (hr : G.Reachable s t) (hne : s ≠ t)
    (D : ℕ) (hd : 0 < D) (hD : D ≤ Fintype.card V) (hp : ∀ v, ports G v ≤ D)
    (a : ℕ) (ha : a+22 ≤ Nat.clog 2 (Fintype.card V)) :
    let n := Fintype.card V
    ∃ (r : Dispatch V a) (e : ScaleKey V a), r.Realizes hr (fun _ => slotCapacity D) ∧
      ScaleCompiled (r.withScale e) hr (fun _ => slotCapacity D) ∧
      ScalePrice (r.withScale e) G s t D (fun d => logPrice n * Real.sqrt (2*(D:ℝ)) *
        Real.sqrt ((n:ℝ)*d)) := by
  dsimp only
  rw [← funext (list_price (Fintype.card V) D)]
  exact scale_guard_slots hG hr hne D hd hD hp a ha

theorem scale_guard_matrix (hG : G.IsAcyclic) (hr : G.Reachable s t) (hne : s ≠ t)
    (a : ℕ) (ha : a+22 ≤ Nat.clog 2 (Fintype.card V)) :
    let n := Fintype.card V
    ∃ (r : Dispatch V a) (e : ScaleKey V a), r.Realizes hr (fun _ => slotCapacity n) ∧
      ScaleCompiled (r.withScale e) hr (fun _ => slotCapacity n) ∧
      ScalePrice (r.withScale e) G s t n (fun d => logPrice n * Real.sqrt 2 * n * Real.sqrt d) := by
  dsimp only
  rw [← funext (matrix_price (Fintype.card V))]
  exact scale_guard_slots hG hr hne _ (Fintype.card_pos_iff.mpr ⟨s⟩) le_rfl (ports_le G) a ha

theorem scale_guard_default (hG : G.IsAcyclic) (hr : G.Reachable s t) (hne : s ≠ t)
    (D : ℕ) (hd : 0 < D) (hD : D ≤ Fintype.card V) (hp : ∀ v, ports G v ≤ D)
    (a : ℕ) (ha : a+22 ≤ Nat.clog 2 (Fintype.card V)) :
    let n := Fintype.card V
    ∃ (r : Dispatch V a) (e : ScaleKey V a), r.Realizes hr (fun _ => slotCapacity D) ∧
      ScaleCompiled (r.withScale e) hr (fun _ => slotCapacity D) ∧
      ScaleBill (r.withScale e) G s t D (n-1) (slotPrice n D) := by
  obtain ⟨r,e,h,hR,hp⟩ := scale_guard_slots hG hr hne D hd hD hp a ha
  exact ⟨r,e,h,hR,hp _ (default_distance hr) (Nat.sub_le _ _)⟩

end PathPrinting.Forest
