module

public import PathPrinting.CrossLabel

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks
open SimpleGraph GraphFlow Electrical Balls Paid
open scoped GraphFlow

variable {V : Type} [Fintype V] {G : SimpleGraph V} {x y v : V} {f : V → ℝ}
    {Q : G.Walk x y} {L M : ℕ} {R T : ℝ} {c : V → ℕ} {P : Settings}
    {i : Fin (P.clocks+1)}

/-- Fixed endpoint labels, otherwise two fresh readings and one
comparison. Larger signal means smaller resistance. -/
def classify (P : Settings) (c : V → ℕ) (L : ℕ) (i : Fin (P.clocks+1))
    (G : SimpleGraph V) (x y v : V) : Paid Bool := by
  classical
  exact if v = x then ret true else if v = y then ret false else
    (ratio P c L i G x v).seq fun a =>
      (ratio P c L i G y v).send fun b => decide (b ≤ a)

theorem classify_meets (h : Tuned G x y c M P i T) (hf : Potential G x y f)
    (hR : IsResistance G x y R) (hL : 1 ≤ L) (hl : L ≤ M) (he : 400*L*P.θ ≤ R)
    (hq : Q.IsPath) (hql : Q.length ≤ L) (hv : v ∈ Q.support) :
    Meets (classify P c L i G x y v) (Label f v) (2*T) (2*P.η) := by
  have hit := inside_walk le_rfl Q (hql.trans hl)
  have hη := h.precision.risk.le
  rw [two_mul,two_mul]
  unfold classify
  split
  · rename_i h₁
    exact ret_meets (by simp [Label,h₁,hf.left]; norm_num)
      (add_nonneg h.nonneg h.nonneg) (add_nonneg hη hη)
  split
  · rename_i h₂
    exact ret_meets (by simp [Label,h₂,hf.right]; norm_num)
      (add_nonneg h.nonneg h.nonneg) (add_nonneg hη hη)
  obtain ⟨N,hN⟩ := exists_orientation G
  have hx := hit _ Q.start_mem_support
  have hy := hit _ Q.end_mem_support
  have hz := hit _ hv
  obtain ⟨l,r,rfl⟩ := Walk.mem_support_iff_exists_append.mp hv
  rw [Walk.length_append] at hql
  obtain ⟨A,hA,hAE⟩ := exists_electric_le_path G N hN l hq.of_append_left
  obtain ⟨B,hB,hBE⟩ := exists_electric_le_path G N hN r.reverse hq.of_append_right.reverse
  rw [Walk.length_reverse] at hBE
  apply (h.signal le_rfl hL hl hx hz hN hA).seq hη
  intro a ha
  apply (h.signal le_rfl hL hl hy hz hN hB).send
  intro b hb
  exact hf.compare hR hN hA hB (by exact_mod_cast hL)
    (hAE.trans (Nat.cast_le.mpr (by omega))) (hBE.trans (Nat.cast_le.mpr (by omega)))
    (by linarith) ha hb

end PathPrinting.Blocks
