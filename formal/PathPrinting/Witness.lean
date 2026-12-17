module

public import PathPrinting.Promise
public import PathPrinting.ClockReuse

@[expose] public section
noncomputable section
namespace PathPrinting.GraphFlow
open SimpleGraph

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {x y : V}

/-- In contrast to `DeletionCount`, the lower bound here is a fraction
of length, not of resistance. -/
def DenseMarks (p : G.Walk x y) (μ : ℝ) : Prop :=
  ∀ ⦃a b⦄ (w : G.Walk a b), w.IsSubwalk p → μ * w.length ≤ (costlyEdges w).card

def Witness (p : G.Walk x y) (μ : ℝ) : Prop :=
  p.length = G.dist x y ∧ DenseMarks p μ

/-- An exact unit step on a single edge, constant along all other edges. -/
def BridgeCut (G : SimpleGraph V) (x y : V) : Prop :=
  ∃ f : V → ℝ, f x = 1 ∧ f y = 0 ∧
    ∀ ⦃u v⦄, G.Adj u v → s(u,v) ≠ s(x,y) → f u = f v

omit [Fintype V] in
lemma BridgeCut.symm (h : BridgeCut G x y) : BridgeCut G y x := by
  obtain ⟨f, hx, hy, hf⟩ := h
  refine ⟨fun v => 1 - f v, by simp [hy], by simp [hx], ?_⟩
  intro u v hadj hne
  rw [Sym2.eq_swap (a := y)] at hne
  simp only [hf hadj hne]

theorem Witness.deletionCount {p : G.Walk x y} {μ : ℝ} (h : Witness p μ) (hμ : 0 < μ) :
    DeletionCount p μ := by
  obtain ⟨N,hN⟩ := exists_orientation G
  intro a b w hw hpos
  have hpath := Walk.isPath_of_isSubwalk hw (p.isPath_of_length_eq_dist h.1)
  have hab : a ≠ b := by
    intro he
    subst b
    exact hpos.ne' (Walk.isPath_iff_nil.mp hpath).length_eq_zero
  obtain ⟨F,hF,hbound⟩ := exists_electric_le_path G N hN w hpath
  exact ⟨_, electric_resistance N hN hab hF,
    (mul_le_mul_of_nonneg_left hbound hμ.le).trans (h.2 w hw)⟩

theorem witness_of_count (p : G.Walk x y) (hp : p.IsPath) {β μ : ℝ} (hβ : 0 < β)
    (H : DeletionCount p β) (hμ : μ * Flow.lengthFactor β ≤ β) :
    Witness p μ := by
  obtain ⟨hs,hcount⟩ := shortest_and_resistance p hp hβ H
  refine ⟨hs, ?_⟩
  intro a b w hw
  by_cases hpos : 0 < w.length
  · obtain ⟨r, hr, hratio, hm⟩ := hcount w hw hpos
    by_cases hμ' : 0 ≤ μ
    · have hlen : (w.length : ℝ) ≤ Flow.lengthFactor β * r := (div_le_iff₀ hr.1).mp hratio
      calc
        _ ≤ μ * (Flow.lengthFactor β * r) := mul_le_mul_of_nonneg_left hlen hμ'
        _ ≤ β * r := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hμ hr.1.le
        _ ≤ _ := hm
    · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hμ') (Nat.cast_nonneg _)).trans
        (Nat.cast_nonneg _)
  · simp [Nat.eq_zero_of_not_pos hpos]

end PathPrinting.GraphFlow
