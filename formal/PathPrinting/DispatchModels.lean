module

public import PathPrinting.DispatchPower

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

open SimpleGraph Terminal
variable {V : Type} [Fintype V] {G : SimpleGraph V} {s t : V} {a : ℕ}

def DispatchPrice (r : Dispatch V a) (G : SimpleGraph V) (s t : V)
    (D : ℕ) (price : ℕ → ℝ) : Prop :=
  let n := Fintype.card V
  ∀ K, G.dist s t ≤ K → K ≤ n →
    r.Accounting K (2*D*n) ∧
    Paid.Meets (r.run K (2*D*n)) (Printed G s t) (price (G.dist s t)) (1/(n:ℝ)^a) ∧
    ∀ w ∈ (r.run K (2*D*n)).support, (w.2:ℝ) ≤ price K + 1

theorem dispatch_slots (hG : G.IsAcyclic) (hr : G.Reachable s t) (hne : s ≠ t)
    (D : ℕ) (hd : 0 < D) (hD : D ≤ Fintype.card V) (hp : ∀ v, ports G v ≤ D)
    (a : ℕ) (ha : a+22 ≤ Nat.clog 2 (Fintype.card V)) :
    let n := Fintype.card V
    ∃ r : Dispatch V a, r.Realizes hr (fun _ => slotCapacity D) ∧
      DispatchPrice r G s t D (slotPrice n D) := by
  let n := Fintype.card V
  have hM : 2*D*n ≤ 2*n^2 := by
    rw [sq,← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hD)
  obtain ⟨r,h⟩ := dispatcher hr a (fun _ => slotCapacity D) (vertices_two hne) ha
  refine ⟨r,h,fun K hk hk' => ⟨h.accounting ha hk' hM,?_⟩⟩
  rw [h.run_eq (by omega) hk' hM]
  exact (stream_slots hG hr hne D hd hD hp a ha hk hk').2

theorem dispatch_list (hG : G.IsAcyclic) (hr : G.Reachable s t) (hne : s ≠ t)
    (D : ℕ) (hd : 0 < D) (hD : D ≤ Fintype.card V) (hp : ∀ v, ports G v ≤ D)
    (a : ℕ) (ha : a+22 ≤ Nat.clog 2 (Fintype.card V)) :
    let n := Fintype.card V
    ∃ r : Dispatch V a, r.Realizes hr (fun _ => slotCapacity D) ∧
      DispatchPrice r G s t D (fun d => logPrice n * Real.sqrt (2*(D:ℝ)) *
        Real.sqrt ((n:ℝ)*d)) := by
  dsimp only
  rw [← funext (list_price (Fintype.card V) D)]
  exact dispatch_slots hG hr hne D hd hD hp a ha

theorem dispatch_matrix (hG : G.IsAcyclic) (hr : G.Reachable s t) (hne : s ≠ t)
    (a : ℕ) (ha : a+22 ≤ Nat.clog 2 (Fintype.card V)) :
    let n := Fintype.card V
    ∃ r : Dispatch V a, r.Realizes hr (fun _ => slotCapacity n) ∧
      DispatchPrice r G s t n (fun d => logPrice n * Real.sqrt 2 * n * Real.sqrt d) := by
  dsimp only
  rw [← funext (matrix_price (Fintype.card V))]
  exact dispatch_slots hG hr hne _ (Fintype.card_pos_iff.mpr ⟨s⟩) le_rfl (ports_le G) a ha

theorem dispatch_default (hG : G.IsAcyclic) (hr : G.Reachable s t) (hne : s ≠ t)
    (D : ℕ) (hd : 0 < D) (hD : D ≤ Fintype.card V) (hp : ∀ v, ports G v ≤ D)
    (a : ℕ) (ha : a+22 ≤ Nat.clog 2 (Fintype.card V)) :
    let n := Fintype.card V
    ∃ r : Dispatch V a, r.Realizes hr (fun _ => slotCapacity D) ∧
      r.Accounting (n-1) (2*D*n) ∧
      Paid.Meets (r.run (n-1) (2*D*n)) (Printed G s t) (slotPrice n D (G.dist s t)) (1/(n:ℝ)^a) ∧
      ∀ w ∈ (r.run (n-1) (2*D*n)).support, (w.2:ℝ) ≤ slotPrice n D (n-1) + 1 := by
  obtain ⟨r,h,hp⟩ := dispatch_slots hG hr hne D hd hD hp a ha
  exact ⟨r,h,hp _ (default_distance hr) (Nat.sub_le _ _)⟩

end PathPrinting.Forest
