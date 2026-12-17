module

public import PathPrinting.NeighborPad
public import PathPrinting.RawTable
public import PathPrinting.ModelRates

@[expose] public section
noncomputable section
namespace PathPrinting.Balls
open SimpleGraph Slots Paid Forest Physical

variable {V : Type} [Fintype V] [LinearOrder V] {b A : ℕ} {α : ℝ}

def Settings.listLaw (P : Settings) (G : SimpleGraph V) (D : ℕ)
    (L : Lists G (Nat.clog 2 D)) (b A : ℕ) (α : ℝ) (s t : V) (K : ℕ) (δ : ℝ) :=
  P.bankLaw L.neighbor G b A α s t K (2*(D:ℝ)*Fintype.card V) δ

theorem list_root (N D d : ℕ) :
    Real.sqrt ((d:ℝ)*(2*(2*(D:ℝ)*N))) = 2*Real.sqrt D*Real.sqrt ((N:ℝ)*d) := by
  rw [show (d:ℝ)*(2*(2*(D:ℝ)*N)) = 4*D*(N*d:ℝ) by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
  norm_num

/-- Logical neighbor-list specialization. The measured walk uses
the graph layout; local exploration uses the supplied forward ports. -/
theorem ball_list (V : Type) [Fintype V] [LinearOrder V]
    (hb : 1 ≤ b) (hA : b ≤ A) (ha : 0 < α) (ha' : α ≤ 1)
    (D : ℕ) (hD : 0 < D) (δ : ℝ) (hd : 0 < δ) :
    let N := Fintype.card V
    ∃ P : Settings, P.Ready b A α ∧
      threshold b A α < 2*P.γ ∧ P.Planned b α N (2*(2*(D:ℝ)*N)) (nodeBudget A α N (δ/2)) ∧
      ∀ (G : SimpleGraph V) (s t : V) (L : Lists G (Nat.clog 2 D)) (K : ℕ),
        let C := P.slotRate b A α N δ * (2*Real.sqrt D)
        let law := P.listLaw G D L b A α s t K δ
        Bound law ⌈C * Real.sqrt ((N:ℝ)*K)⌉₊ ∧
        (G.dist s t ≤ K → (∃ p : G.Walk s t, Promise p b A α) →
          Meets law (Printed G s t) (C * Real.sqrt ((N:ℝ)*G.dist s t)) δ) := by
  intro N
  obtain ⟨P,h,hγ,_,hplan,hall⟩ := ball_bank V hb hA ha ha' (2*(D:ℝ)*N) δ hd
  refine ⟨P,h,hγ,hplan,?_⟩
  intro G s t L K C law
  let c := fun _ : V => slotCapacity D
  obtain ⟨hl,hu⟩ := slotCapacity_bounds hD
  have hm : OnePin.mass (cut G s (weight c)) ≤ 2*(D:ℝ)*N := by
    unfold weight
    rw [terminal_mass]
    have hc : ∑ v ∈ zone G s, c v ≤ 2*D*N := by
      refine (Finset.sum_le_sum_of_subset (Finset.subset_univ (zone G s))).trans ?_
      simp only [c, Finset.sum_const,Finset.card_univ, smul_eq_mul]
      rw [mul_comm]
      exact Nat.mul_le_mul_right _ hu
    exact_mod_cast hc
  obtain ⟨hcap,hs⟩ := hall G s t c L.neighbor K
  have hs' := hs (lists_covers L) (fun _ => hD.trans_le hl) hm
  rw [list_root,← mul_assoc] at hcap
  refine ⟨hcap,fun hk hw => (hs' hk hw).weaken (fun _ q => q) ?_ le_rfl⟩
  unfold C
  rw [mul_assoc,← list_root]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm (by positivity)) (by positivity)))
    (h.slotRate_nonneg N δ)

theorem ball_matrix (V : Type) [Fintype V] [LinearOrder V] [Nonempty V]
    (hb : 1 ≤ b) (hA : b ≤ A) (ha : 0 < α) (ha' : α ≤ 1) (δ : ℝ) (hd : 0 < δ) :
    let N := Fintype.card V
    ∃ P : Settings, P.Ready b A α ∧
      threshold b A α < 2*P.γ ∧ P.Planned b α N (2*(2*(N:ℝ)*N)) (nodeBudget A α N (δ/2)) ∧
      ∀ (G : SimpleGraph V) (s t : V) (K : ℕ),
        let C := P.slotRate b A α N δ * 2
        let law := P.listLaw G N (matrix G (vertexId V)).lists b A α s t K δ
        Bound law ⌈C * N * Real.sqrt K⌉₊ ∧
        (G.dist s t ≤ K → (∃ p : G.Walk s t, Promise p b A α) →
          Meets law (Printed G s t) (C * N * Real.sqrt (G.dist s t)) δ) := by
  intro N
  obtain ⟨P,h,hγ,hplan,hall⟩ := ball_list V hb hA ha ha' N Fintype.card_pos δ hd
  refine ⟨P,h,hγ,hplan,?_⟩
  intro G s t K C law
  have he (d : ℕ) : P.slotRate b A α N δ * (2*Real.sqrt N) * Real.sqrt ((N:ℝ)*d) =
      C*N*Real.sqrt d := by
    rw [Real.sqrt_mul (Nat.cast_nonneg _)]
    unfold C
    linear_combination P.slotRate b A α N δ * 2 * Real.sqrt d *
      Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) N)
  have hbank := hall G s t (matrix G (vertexId V)).lists K
  dsimp only at hbank
  unfold N at he hbank
  rw [he,he] at hbank
  exact hbank

end PathPrinting.Balls
