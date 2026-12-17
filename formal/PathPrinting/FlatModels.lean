module

public import PathPrinting.FlatPower
public import PathPrinting.DispatchModels

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

open SimpleGraph Terminal
variable {V : Type} [Fintype V] {G : SimpleGraph V} {s t : V} {a : ℕ}

def FlatBill (R : PrintMachine V a) (G : SimpleGraph V) (s t : V)
    (D K : ℕ) (price : ℕ → ℝ) : Prop :=
  let n := Fintype.card V
  Flat.Safe R.next (limit n a K (2*D*n)) (loaded R K (2*D*n))
      (powerCutoff n K (2*D*n)) ∧
    Paid.Meets (counted R K (2*D*n))
      (Flat.OnTime (Printed G s t) (price (G.dist s t)) (startup n a))
      (price (G.dist s t)) (1/(n:ℝ)^a) ∧
    ∀ z ∈ (counted R K (2*D*n)).support,
      (z.2:ℝ) ≤ price K + 1 ∧ z.1.2 ≤ 5*z.2 + startup n a

def FlatPrice (R : PrintMachine V a) (G : SimpleGraph V) (s t : V)
    (D : ℕ) (price : ℕ → ℝ) : Prop :=
  let n := Fintype.card V
  ∀ K, G.dist s t ≤ K → K ≤ n → FlatBill R G s t D K price

theorem flat_slots (hG : G.IsAcyclic) (hr : G.Reachable s t) (hne : s ≠ t)
    (D : ℕ) (hd : 0 < D) (hD : D ≤ Fintype.card V) (hp : ∀ v, ports G v ≤ D)
    (a : ℕ) (ha : a+22 ≤ Nat.clog 2 (Fintype.card V)) :
    let n := Fintype.card V
    ∃ R : PrintMachine V a, Compiled R hr (fun _ => slotCapacity D) ∧
      FlatPrice R G s t D (slotPrice n D) := by
  let n := Fintype.card V
  have hM : 2*D*n ≤ 2*n^2 := by
    rw [sq,← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hD)
  obtain ⟨R,h⟩ := flat_machine hr a (fun _ => slotCapacity D) (vertices_two hne) ha
  refine ⟨R,h,fun K hk hk' => ?_⟩
  have hs := stream_slots hG hr hne D hd hD hp a ha hk hk'
  have hf := h.safe hk' hM
  refine ⟨hf.1, (h.counted_iff hk' hM _ _ _).mpr hs.2.1, ?_⟩
  intro z hz
  exact ⟨hs.2.2 _ ((hf.2 z hz).1), (hf.2 z hz).2.2.1⟩

theorem flat_list (hG : G.IsAcyclic) (hr : G.Reachable s t) (hne : s ≠ t)
    (D : ℕ) (hd : 0 < D) (hD : D ≤ Fintype.card V) (hp : ∀ v, ports G v ≤ D)
    (a : ℕ) (ha : a+22 ≤ Nat.clog 2 (Fintype.card V)) :
    let n := Fintype.card V
    ∃ R : PrintMachine V a, Compiled R hr (fun _ => slotCapacity D) ∧
      FlatPrice R G s t D (fun d => logPrice n * Real.sqrt (2*(D:ℝ)) *
        Real.sqrt ((n:ℝ)*d)) := by
  dsimp only
  rw [← funext (list_price (Fintype.card V) D)]
  exact flat_slots hG hr hne D hd hD hp a ha

theorem flat_matrix (hG : G.IsAcyclic) (hr : G.Reachable s t) (hne : s ≠ t)
    (a : ℕ) (ha : a+22 ≤ Nat.clog 2 (Fintype.card V)) :
    let n := Fintype.card V
    ∃ R : PrintMachine V a, Compiled R hr (fun _ => slotCapacity n) ∧
      FlatPrice R G s t n (fun d => logPrice n * Real.sqrt 2 * n * Real.sqrt d) := by
  dsimp only
  rw [← funext (matrix_price (Fintype.card V))]
  exact flat_slots hG hr hne _ (Fintype.card_pos_iff.mpr ⟨s⟩) le_rfl (ports_le G) a ha

theorem flat_default (hG : G.IsAcyclic) (hr : G.Reachable s t) (hne : s ≠ t)
    (D : ℕ) (hd : 0 < D) (hD : D ≤ Fintype.card V) (hp : ∀ v, ports G v ≤ D)
    (a : ℕ) (ha : a+22 ≤ Nat.clog 2 (Fintype.card V)) :
    let n := Fintype.card V
    ∃ R : PrintMachine V a, Compiled R hr (fun _ => slotCapacity D) ∧
      FlatBill R G s t D (n-1) (slotPrice n D) := by
  obtain ⟨R,h,hp⟩ := flat_slots hG hr hne D hd hD hp a ha
  exact ⟨R,h,hp _ (default_distance hr) (Nat.sub_le _ _)⟩

end PathPrinting.Forest
