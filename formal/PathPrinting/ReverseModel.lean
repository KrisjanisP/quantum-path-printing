module

public import PathPrinting.ReversePrice
public import PathPrinting.RivalBound

@[expose] public section
namespace PathPrinting.Hidden
open Adversary Physical Segment

variable {K n r T : ℕ} {hk : K < n} {H J : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup J] [InnerProductSpace ℂ J]

/-- Query one directed matrix address. The paired inputs have the same
public endpoints and distance, and require different ordered outputs. -/
def PrintsMatrix (hk : K < n)
    (ok : (Fin n × Fin n → Word 1) → List (Fin n) → Prop) : Prop :=
  ∀ G, Instance G (first hk) (last hk) K →
    ∃ w : G.Walk (first hk) (last hk), w.IsPath ∧ ok (matrixRaw G) w.support

theorem PrintsMatrix.forced (hK : 0 < K) {ok} (h : PrintsMatrix hk ok) (x : Orders hk) :
    ok (oracle x) (labels x) := by
  obtain ⟨w,hw,ha⟩ := h _ (valid hK x)
  rw [← Segment.unique x w hw]
  exact ha

set_option maxHeartbeats 600000 in
theorem Segment.classical (hr : 4*r ≤ K) (hK : 0 < K)
    (d : PMF (Tree (Fin n × Fin n) (Word 1) (List (Fin n)) T))
    (h : PrintsMatrix hk (Wins d)) : r*r ≤ 12*T := by
  have : Nonempty (Orders hk) := populated hk
  have hs : ∀ (x : Orders hk) (i : Fin n × Fin n),
      ∑ a : Cuts r, quote heavy (x,a) i ≤ 2 := by
    intro x i
    unfold quote
    dsimp only
    exact heavy_sum _ _ _
  have ht := Tree.randomized oracle labels (Fintype.card (Cuts r)) 2 (by positivity)
    (Tree.weighted oracle labels (Segment.flip hk hr) (quote heavy) 2 (by norm_num)
      (fun z i => heavy_nonneg _ _ _) hs (classical_charge hr)
      (fun z => different hr z.1 z.2)) d (h.forced hK)
  rw [Fintype.card_prod,Fintype.card_fin] at ht
  have he : ((r*r:ℕ):ℝ) ≤ 12*T := by linarith
  exact_mod_cast he

theorem Segment.quantum (hr : 4*r ≤ K) (hp : 0 < r)
    (c : Circuit (Fin n × Fin n) (Word 1) H J (List (Fin n)))
    (h : PrintsMatrix hk (c.Wins T)) : (r:ℝ)*Real.sqrt r ≤ 144*T := by
  have : Nonempty (Orders hk) := populated hk
  have : Nonempty (Fin r) := ⟨⟨0,hp⟩⟩
  have ht := tariff_bound (quantum_charge hk hr) hp labels
    (fun z => different hr z.1 z.2) c (h.forced (by omega))
  rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] at ht
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (r:ℝ))
  linarith

theorem long_matrix_classical (hK : 4 ≤ K) (hn : n ≤ 64*K)
    (d : PMF (Tree (Fin n × Fin n) (Word 1) (List (Fin n)) T))
    (h : PrintsMatrix hk (Wins d)) : n^2 ≤ 3145728*T := by
  have ha : n ≤ 512*(K/4) := by omega
  calc
    _ ≤ (512*(K/4))^2 := Nat.pow_le_pow_left ha _
    _ = 262144*(K/4*(K/4)) := by ring
    _ ≤ _ := by have := Segment.classical (Nat.mul_div_le K 4) (by omega) d h; omega

theorem long_matrix_quantum (hK : 4 ≤ K) (hn : n ≤ 64*K)
    (c : Circuit (Fin n × Fin n) (Word 1) H J (List (Fin n)))
    (h : PrintsMatrix hk (c.Wins T)) : (n:ℝ)*Real.sqrt K ≤ 221184*T := by
  let r := K/4
  have ha : (n:ℝ) ≤ 512*r := by
    exact_mod_cast (show n ≤ 512*r by unfold r; omega)
  have hb : (K:ℝ) ≤ 9*r := by
    exact_mod_cast (show K ≤ 9*r by unfold r; omega)
  have hs : Real.sqrt K ≤ 3*Real.sqrt r := by
    apply (Real.sqrt_le_left (by positivity)).2
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    linarith
  have ht := Segment.quantum (Nat.mul_div_le K 4) (by omega) c h
  exact (mul_le_mul ha hs (by positivity) (by positivity)).trans (by unfold r; linarith)

end PathPrinting.Hidden
