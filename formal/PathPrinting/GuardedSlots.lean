module

public import PathPrinting.ClockModel
public import PathPrinting.StopModels

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

open SimpleGraph Terminal
variable {V : Type} [Fintype V] {G : SimpleGraph V} {s t : V} {a D : ℕ}

/-- Every bit pattern has a command whose component clocks respect the
queried level at M = 2Dn. Safety and the output law concern actual loads.
Only the joint success estimate requires the distance promise. -/
def GuardedSlots (hr : G.Reachable s t) (a D : ℕ) (price : ℕ → ℝ) :=
  let n := Fintype.card V
  let c := fun _ : V => slotCapacity D
  ∃ P : ClockProgram (Classical.choice hr) a c,
    (∃ r : Dispatch V a, r.Realizes hr c ∧ P.machine = r.withScale P.key) ∧
    ScaleCompiled P.machine hr c ∧
    (∀ b, (P.code b).Limited (2*D*n)) ∧ ScalePrice P.machine G s t D price

theorem guarded_slots (hG : G.IsAcyclic) (hr : G.Reachable s t) (hne : s ≠ t)
    (D : ℕ) (hd : 0 < D) (hD : D ≤ Fintype.card V) (hp : ∀ v, ports G v ≤ D)
    (a : ℕ) (ha : a+22 ≤ Nat.clog 2 (Fintype.card V)) :
    GuardedSlots hr a D (slotPrice (Fintype.card V) D) := by
  obtain ⟨P,hr',hR,hl⟩ := clock_machine hr a (fun _ => slotCapacity D) (vertices_two hne) ha
  obtain ⟨hu,hm⟩ := slot_total V (hd.trans_le hD) hd
  exact ⟨P,hr',hR,hl _ hu hm,hR.slot_price hG hne D hd hD hp ha⟩

theorem guarded_list (hG : G.IsAcyclic) (hr : G.Reachable s t) (hne : s ≠ t)
    (D : ℕ) (hd : 0 < D) (hD : D ≤ Fintype.card V) (hp : ∀ v, ports G v ≤ D)
    (a : ℕ) (ha : a+22 ≤ Nat.clog 2 (Fintype.card V)) :
    let n := Fintype.card V
    GuardedSlots hr a D (fun d => logPrice n * Real.sqrt (2*(D:ℝ)) * Real.sqrt ((n:ℝ)*d)) := by
  dsimp only
  rw [← funext (list_price (Fintype.card V) D)]
  exact guarded_slots hG hr hne D hd hD hp a ha

theorem guarded_matrix (hG : G.IsAcyclic) (hr : G.Reachable s t) (hne : s ≠ t)
    (a : ℕ) (ha : a+22 ≤ Nat.clog 2 (Fintype.card V)) :
    let n := Fintype.card V
    GuardedSlots hr a n (fun d => logPrice n * Real.sqrt 2 * n * Real.sqrt d) := by
  dsimp only
  rw [← funext (matrix_price (Fintype.card V))]
  exact guarded_slots hG hr hne _ (Fintype.card_pos_iff.mpr ⟨s⟩) le_rfl (ports_le G) a ha

theorem GuardedSlots.default {hr : G.Reachable s t} {price : ℕ → ℝ}
    (h : GuardedSlots hr a D price) :
    let n := Fintype.card V
    ∃ P : ClockProgram (Classical.choice hr) a (fun _ => slotCapacity D),
      (∀ b, (P.code b).Limited (2*D*n)) ∧ ScaleBill P.machine G s t D (n-1) price := by
  obtain ⟨P,_,_,hl,hp⟩ := h
  exact ⟨P,hl,hp _ (default_distance hr) (Nat.sub_le _ _)⟩

end PathPrinting.Forest
