module

public import PathPrinting.CrossPins
public import PathPrinting.CrossOrder

@[expose] public section
namespace PathPrinting.Blocks
open SimpleGraph
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {x y : V}
    {Q : G.Walk x y} {i j k : ℕ} {L : ℝ} {f : V → ℝ}

/-- The two stops bracket a high-to-low step of a simple route. -/
structure Crossing (Q : G.Walk x y) (f : V → ℝ) (L : ℝ) (i k j : ℕ) : Prop where
  simple : Q.IsPath
  short : (Q.length : ℝ) ≤ L
  left : i ≤ k
  right : k < j
  bound : j ≤ Q.length
  high : 9/20 ≤ f (Q.getVert k)
  low : f (Q.getVert (k+1)) ≤ 11/20
  first : Stop G x y (Q.getVert i) L
  last : Stop G x y (Q.getVert j) L

theorem Crossing.positive (h : Crossing Q f L i k j) : 0 < L := by
  have hl : 0 < Q.length := (Nat.zero_le k).trans_lt (h.right.trans_le h.bound)
  exact (show (0:ℝ) < Q.length by exact_mod_cast hl).trans_le h.short

theorem Crossing.voltage (h : Crossing Q f L i k j) (hf : Potential G x y f) :
    7/20 ≤ f (Q.getVert i) ∧ f (Q.getVert j) ≤ 13/20 := by
  have hk : k < Q.length := h.right.trans_le h.bound
  constructor
  · rcases h.left.eq_or_lt with rfl|hlt
    · linarith [h.high]
    have hn : Q.getVert i ∉ (Q.drop k).support :=
      fun hv => hlt.not_ge (final_index h.simple (hlt.le.trans hk.le) hk.le hv)
    have hl := (show ((Q.drop k).length : ℝ) ≤ Q.length by
      exact_mod_cast (show (Q.drop k).length ≤ Q.length by simp [Walk.drop_length])).trans h.short
    linarith [hf.after h.first h.positive (h.simple.drop k) hl hn,h.high]
  · rcases Nat.eq_or_lt_of_le (show k+1 ≤ j from h.right) with e|hlt
    · rw [← e]
      linarith [h.low]
    have hn : Q.getVert j ∉ (Q.take (k+1)).support :=
      fun hv => hlt.not_ge (initial_index h.simple h.bound hk hv)
    have hl := (show ((Q.take (k+1)).length : ℝ) ≤ Q.length by
      exact_mod_cast (show (Q.take (k+1)).length ≤ Q.length by simp [Walk.take_length])).trans h.short
    linarith [hf.before h.last h.positive (h.simple.take (k+1)) hl hn,h.low]

theorem Crossing.order (h : Crossing Q f L i k j) {p : G.Walk x y}
    (hp : p.length = G.dist x y) :
    ∃ r s, r < s ∧ s ≤ p.length ∧ p.getVert r = Q.getVert i ∧ p.getVert s = Q.getVert j := by
  apply h.first.ordered h.last h.positive h.simple h.short (h.left.trans_lt h.right) h.bound
    (p.isPath_of_length_eq_dist hp)
  rw [hp]
  exact (Nat.cast_le.mpr (dist_le Q)).trans h.short

end PathPrinting.Blocks
