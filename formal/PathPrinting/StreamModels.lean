module

public import PathPrinting.StreamCost
public import PathPrinting.ModelRates

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

open SimpleGraph Terminal
variable {V : Type} [Fintype V] {G : SimpleGraph V} {s t : V} {K : ℕ}

def slotStream (hr : G.Reachable s t) (a D K : ℕ) :=
  streamProgram hr a (fun _ => slotCapacity D) K (2*D*Fintype.card V)

def StreamBounds (hr : G.Reachable s t) (a D K : ℕ) (price : ℕ → ℝ) : Prop :=
  let n := Fintype.card V
  let law := slotStream hr a D K
  Nonempty (Registers V a K (2*D*n) ↪ (Fin (streamWidth a * Nat.clog 2 n) → Bool)) ∧
    Paid.Meets law (Printed G s t) (price (G.dist s t)) (1/(n:ℝ)^a) ∧
    ∀ w ∈ law.support, (w.2:ℝ) ≤ price K + 1

theorem stream_slots (hG : G.IsAcyclic) (hr : G.Reachable s t) (hne : s ≠ t)
    (D : ℕ) (hd : 0 < D) (hD : D ≤ Fintype.card V) (hp : ∀ v, ports G v ≤ D)
    (a : ℕ) (ha : a+22 ≤ Nat.clog 2 (Fintype.card V))
    (hk : G.dist s t ≤ K) (hk' : K ≤ Fintype.card V) :
    StreamBounds hr a D K (slotPrice (Fintype.card V) D) := by
  let n := Fintype.card V
  have hM : 2*D*n ≤ 2*n^2 := by
    rw [sq,← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hD)
  obtain ⟨hg,hc⟩ := slot_power hG hr hne D hd hD hp a ha hk
  refine ⟨registers_bits (Classical.choice hr) a K (2*D*n) ha hk' hM,
    (stream_transfer hr a (fun _ => slotCapacity D) K (2*D*n) ha _ _).mpr hg,?_⟩
  intro w hw
  apply hc (Scribe.visible w.1,w.2)
  rw [slotProgram,← stream_eq hr a _ _ _ ha]
  exact (PMF.mem_support_map_iff _ _ _).mpr ⟨w,hw,rfl⟩

theorem stream_list (hG : G.IsAcyclic) (hr : G.Reachable s t) (hne : s ≠ t)
    (D : ℕ) (hd : 0 < D) (hD : D ≤ Fintype.card V) (hp : ∀ v, ports G v ≤ D)
    (a : ℕ) (ha : a+22 ≤ Nat.clog 2 (Fintype.card V))
    (hk : G.dist s t ≤ K) (hk' : K ≤ Fintype.card V) :
    let n := Fintype.card V
    StreamBounds hr a D K
      (fun d => logPrice n * Real.sqrt (2*(D:ℝ)) * Real.sqrt ((n:ℝ)*d)) := by
  have he := funext (list_price (Fintype.card V) D)
  dsimp only
  rw [← he]
  exact stream_slots hG hr hne D hd hD hp a ha hk hk'

theorem stream_matrix (hG : G.IsAcyclic) (hr : G.Reachable s t) (hne : s ≠ t)
    (a : ℕ) (ha : a+22 ≤ Nat.clog 2 (Fintype.card V))
    (hk : G.dist s t ≤ K) (hk' : K ≤ Fintype.card V) :
    let n := Fintype.card V
    StreamBounds hr a n K (fun d => logPrice n * Real.sqrt 2 * n * Real.sqrt d) := by
  have he := funext (matrix_price (Fintype.card V))
  dsimp only
  rw [← he]
  exact stream_slots hG hr hne _ (Fintype.card_pos_iff.mpr ⟨s⟩) le_rfl (ports_le G) a ha hk hk'

theorem default_distance (hr : G.Reachable s t) : G.dist s t ≤ Fintype.card V - 1 := by
  obtain ⟨p,hp⟩ := hr.exists_walk_length_eq_dist
  have h := (p.isPath_of_length_eq_dist hp).length_lt
  omega

theorem stream_default (hG : G.IsAcyclic) (hr : G.Reachable s t) (hne : s ≠ t)
    (D : ℕ) (hd : 0 < D) (hD : D ≤ Fintype.card V) (hp : ∀ v, ports G v ≤ D)
    (a : ℕ) (ha : a+22 ≤ Nat.clog 2 (Fintype.card V)) :
    let n := Fintype.card V
    StreamBounds hr a D (n-1) (slotPrice n D) :=
  stream_slots hG hr hne D hd hD hp a ha (default_distance hr) (Nat.sub_le _ _)

end PathPrinting.Forest
