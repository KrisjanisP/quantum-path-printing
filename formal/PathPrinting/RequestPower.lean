module

public import PathPrinting.TimedStream

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

open SimpleGraph Terminal
variable {V : Type} [Fintype V] {G : SimpleGraph V} {s t : V} {a : ℕ}

/-- One fixed-input family, chosen before the bounds on distance and
volume. `Within` checks before each single reading on every branch.
`Fields` covers the numeric fields of the running tally; it does not
count the continuation, the cache or a circuit for a reading. -/
theorem request_power (hG : G.IsAcyclic) (hr : G.Reachable s t) (hne : s ≠ t)
    (c : V → ℕ) (hc : ∀ v, 1 ≤ c v) (hp : ∀ v, ports G v ≤ c v)
    (hw : ∑ v, c v ≤ 2*(Fintype.card V)^2)
    (a : ℕ) (ha : a+22 ≤ Nat.clog 2 (Fintype.card V)) :
    let n := Fintype.card V
    ∃ r : RequestProgram V a, r.Realizes hr c ∧
      (∀ x m, (r.lower x m).Within m) ∧
      ∀ K M, G.dist s t ≤ K → K ≤ n → volume G s c ≤ M → M ≤ 2*n^2 →
        (∀ x m, m ≤ powerCutoff n K M → (r x m).Fields (2^(400*Nat.clog 2 n)-1)) ∧
        Nonempty (Registers V a K M ↪ (Fin (streamWidth a * Nat.clog 2 n) → Bool)) ∧
        Paid.Bound (r.run K M) (powerCutoff n K M) ∧
        Paid.Meets (r.run K M) (Printed G s t)
          (powerRate n * Real.sqrt ((G.dist s t:ℝ)*volume G s c)) (1/(n:ℝ)^a) := by
  obtain ⟨r,h⟩ := request_program hr a c
  refine ⟨r,h,h.within,?_⟩
  intro K M hk hk' hm hm'
  refine ⟨fun x _ hb => h.fields ha hk' hm' x hb,?_⟩
  rw [h.run_eq]
  exact stream_power hG hr hne c hc hp hw a ha hk hk' hm hm'

def RequestPrice (r : RequestProgram V a) (G : SimpleGraph V) (s t : V)
    (D : ℕ) (price : ℕ → ℝ) : Prop :=
  let n := Fintype.card V
  ∀ K, G.dist s t ≤ K → K ≤ n →
    Paid.Meets (r.run K (2*D*n)) (Printed G s t) (price (G.dist s t)) (1/(n:ℝ)^a) ∧
    ∀ w ∈ (r.run K (2*D*n)).support, (w.2:ℝ) ≤ price K + 1

theorem request_slots (hG : G.IsAcyclic) (hr : G.Reachable s t) (hne : s ≠ t)
    (D : ℕ) (hd : 0 < D) (hD : D ≤ Fintype.card V) (hp : ∀ v, ports G v ≤ D)
    (a : ℕ) (ha : a+22 ≤ Nat.clog 2 (Fintype.card V)) :
    let n := Fintype.card V
    ∃ r : RequestProgram V a, r.Realizes hr (fun _ => slotCapacity D) ∧
      RequestPrice r G s t D (slotPrice n D) := by
  obtain ⟨r,h⟩ := request_program hr a (fun _ => slotCapacity D)
  refine ⟨r,h,?_⟩
  intro K hk hk'
  rw [h.run_eq]
  exact (stream_slots hG hr hne D hd hD hp a ha hk hk').2

theorem request_list (hG : G.IsAcyclic) (hr : G.Reachable s t) (hne : s ≠ t)
    (D : ℕ) (hd : 0 < D) (hD : D ≤ Fintype.card V) (hp : ∀ v, ports G v ≤ D)
    (a : ℕ) (ha : a+22 ≤ Nat.clog 2 (Fintype.card V)) :
    let n := Fintype.card V
    ∃ r : RequestProgram V a, r.Realizes hr (fun _ => slotCapacity D) ∧
      RequestPrice r G s t D (fun d => logPrice n * Real.sqrt (2*(D:ℝ)) *
        Real.sqrt ((n:ℝ)*d)) := by
  dsimp only
  rw [← funext (list_price (Fintype.card V) D)]
  exact request_slots hG hr hne D hd hD hp a ha

theorem request_matrix (hG : G.IsAcyclic) (hr : G.Reachable s t) (hne : s ≠ t)
    (a : ℕ) (ha : a+22 ≤ Nat.clog 2 (Fintype.card V)) :
    let n := Fintype.card V
    ∃ r : RequestProgram V a, r.Realizes hr (fun _ => slotCapacity n) ∧
      RequestPrice r G s t n (fun d => logPrice n * Real.sqrt 2 * n * Real.sqrt d) := by
  dsimp only
  rw [← funext (matrix_price (Fintype.card V))]
  exact request_slots hG hr hne _ (Fintype.card_pos_iff.mpr ⟨s⟩) le_rfl (ports_le G) a ha

theorem request_default (hG : G.IsAcyclic) (hr : G.Reachable s t) (hne : s ≠ t)
    (D : ℕ) (hd : 0 < D) (hD : D ≤ Fintype.card V) (hp : ∀ v, ports G v ≤ D)
    (a : ℕ) (ha : a+22 ≤ Nat.clog 2 (Fintype.card V)) :
    let n := Fintype.card V
    ∃ r : RequestProgram V a, r.Realizes hr (fun _ => slotCapacity D) ∧
      Paid.Meets (r.run (n-1) (2*D*n)) (Printed G s t) (slotPrice n D (G.dist s t)) (1/(n:ℝ)^a) ∧
      ∀ w ∈ (r.run (n-1) (2*D*n)).support, (w.2:ℝ) ≤ slotPrice n D (n-1) + 1 := by
  obtain ⟨r,h,hp⟩ := request_slots hG hr hne D hd hD hp a ha
  exact ⟨r,h,hp _ (default_distance hr) (Nat.sub_le _ _)⟩

end PathPrinting.Forest
