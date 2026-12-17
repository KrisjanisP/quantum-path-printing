module

public import PathPrinting.BallTariff

@[expose] public section
noncomputable section
namespace PathPrinting.Balls
open SimpleGraph Paid Forest Physical

variable {b A k : ℕ} {a α C : ℝ}

/-- Combined controlled powers and reserved search lookups for the
list convention. The factor involving D is constant at bounded degree. -/
theorem list_price (V : Type) [Fintype V] [LinearOrder V] (D : ℕ)
    (hD : 0 < D) (hDN : D ≤ Fintype.card V)
    (hb : 1 ≤ b) (hA : b ≤ A) (ha : 0 < α) (ha' : α ≤ 1) (ha0 : 0 ≤ a)
    (hc : 0 ≤ C) (hbound : (A:ℝ) ≤ C*(widthLog (Fintype.card V):ℝ)^k) :
    let N := Fintype.card V
    let δ := (N:ℝ)^(-a)
    let F := logPrice N k α a C * (2*Real.sqrt D)
    ∃ P : Settings, P.Ready b A α ∧ P.Sized b A α N δ ∧
      ∀ (G : SimpleGraph V) (s t : V) (L : Lists G (Nat.clog 2 D)) (K : ℕ),
        let law := P.listLaw G D L b A α s t K δ
        Bound law ⌈F * Real.sqrt ((N:ℝ)*K)⌉₊ ∧
        (G.dist s t ≤ K ∧ (∃ p : G.Walk s t, Promise p b A α) →
          Meets law (Printed G s t) (F * Real.sqrt ((N:ℝ)*G.dist s t)) δ) := by
  intro N δ F
  have hn : 1 ≤ N := hD.trans_le hDN
  obtain ⟨P,h,hγ,hp,hall⟩ := ball_list V hb hA ha ha' D hD δ (confidence_range hn ha0).1
  have hm : 2*(2*(D:ℝ)*N) ≤ 4*(N:ℝ)^2 := by
    have hd : (D:ℝ) ≤ N := by exact_mod_cast hDN
    nlinarith
  obtain ⟨hs,he⟩ := hp.logarithmic hγ hb hA ha ha' hn ha0 hm hc hbound
  refine ⟨P,h,hs,?_⟩
  intro G s t L K law
  obtain ⟨hcap,hok⟩ := hall G s t L K
  apply widen_invoice (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_right he (by positivity))
  exact ⟨hcap,fun q => hok q.1 q.2⟩

theorem matrix_price (V : Type) [Fintype V] [LinearOrder V] [Nonempty V]
    (hb : 1 ≤ b) (hA : b ≤ A) (ha : 0 < α) (ha' : α ≤ 1) (ha0 : 0 ≤ a)
    (hc : 0 ≤ C) (hbound : (A:ℝ) ≤ C*(widthLog (Fintype.card V):ℝ)^k) :
    let N := Fintype.card V
    let δ := (N:ℝ)^(-a)
    let F := logPrice N k α a C * 2
    ∃ P : Settings, P.Ready b A α ∧ P.Sized b A α N δ ∧
      ∀ (G : SimpleGraph V) (s t : V) (K : ℕ),
        let law := P.listLaw G N (matrix G (vertexId V)).lists b A α s t K δ
        Bound law ⌈F * N * Real.sqrt K⌉₊ ∧
        (G.dist s t ≤ K ∧ (∃ p : G.Walk s t, Promise p b A α) →
          Meets law (Printed G s t) (F * N * Real.sqrt (G.dist s t)) δ) := by
  intro N δ F
  have hn : 1 ≤ N := Fintype.card_pos
  obtain ⟨P,h,hγ,hp,hall⟩ := ball_matrix V hb hA ha ha' δ (confidence_range hn ha0).1
  have hm : 2*(2*(N:ℝ)*N) ≤ 4*(N:ℝ)^2 := by linarith
  obtain ⟨hs,he⟩ := hp.logarithmic hγ hb hA ha ha' hn ha0 hm hc hbound
  refine ⟨P,h,hs,?_⟩
  intro G s t K law
  obtain ⟨hcap,hok⟩ := hall G s t K
  apply widen_invoice (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he (by positivity)) (by positivity))
  exact ⟨hcap,fun q => hok q.1 q.2⟩

end PathPrinting.Balls
