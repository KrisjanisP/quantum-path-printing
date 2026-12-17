module

public import PathPrinting.BallOnline

@[expose] public section
noncomputable section
namespace PathPrinting.Balls
open Physical

variable {b A k : ℕ} {a α C : ℝ}

/-- Every neighborhood search runs against the same forward list XOR.
Walk measurements retain their finite-stage controlled-power tariff. -/
theorem online_list (V : Type) [Fintype V] [LinearOrder V] (D : ℕ)
    (hD : 0 < D) (hDN : D ≤ Fintype.card V)
    (hb : 1 ≤ b) (hA : b ≤ A) (ha : 0 < α) (ha' : α ≤ 1) (ha0 : 0 ≤ a)
    (hc : 0 ≤ C) (hbound : (A:ℝ) ≤ C*(widthLog (Fintype.card V):ℝ)^k) :
    let N := Fintype.card V
    let δ := (N:ℝ)^(-a)
    let F := logPrice N k α a C * (2*Real.sqrt D)
    ∃ P : Settings, P.Ready b A α ∧ P.Sized b A α N δ ∧
      ∀ (G : SimpleGraph V) (L : Lists G (Nat.clog 2 D)) (u : ℕ) (label : V ↪ Word u),
        ∃ T : Body P G (doubleBank L.neighbor) (Routes.listWires label (Nat.clog 2 D))
            (L.raw label) (P.repetitions b A α N δ) b A α,
          ∀ (s t : V) (K : ℕ),
            T.Delivers s t K (2*(2*(D:ℝ)*N)) ⌈F * Real.sqrt ((N:ℝ)*K)⌉₊
              (G.dist s t ≤ K ∧ ∃ p : G.Walk s t, Promise p b A α)
              (F * Real.sqrt ((N:ℝ)*G.dist s t)) δ := by
  intro N δ F
  have hn : 1 ≤ N := hD.trans_le hDN
  obtain ⟨P,h,hs,hall⟩ := list_price V D hD hDN hb hA ha ha' ha0 hc hbound
  obtain ⟨hd,h1⟩ := confidence_range hn ha0
  have hr := P.repetitions_pos b A α N hd h1
  refine ⟨P,h,hs,?_⟩
  intro G L u label
  obtain ⟨T⟩ := P.body G (Routes.list_supplies label L) (P.repetitions b A α N δ) b A α
  refine ⟨T,?_⟩
  intro s t K
  have ht := hs.timer_le h hn ha0 ha hc hbound K (2*(2*(D:ℝ)*N))
  have he : logPrice N k α a C * Real.sqrt ((K:ℝ)*(2*(2*(D:ℝ)*N))) =
      F * Real.sqrt ((N:ℝ)*K) := by
    rw [list_root]
    exact (mul_assoc _ _ _).symm
  rw [he] at ht
  exact T.deliver (fun _ => by unfold padded; positivity) hr (hb.trans hA)
    s t K _ ht (hall G s t L K).2

/-- The matrix search uses one raw adjacency bit at a valid pair, with
logical dummy columns and the extra half ignored by the decoder. -/
theorem online_matrix (V : Type) [Fintype V] [LinearOrder V] [Nonempty V]
    (hb : 1 ≤ b) (hA : b ≤ A) (ha : 0 < α) (ha' : α ≤ 1) (ha0 : 0 ≤ a)
    (hc : 0 ≤ C) (hbound : (A:ℝ) ≤ C*(widthLog (Fintype.card V):ℝ)^k) :
    let N := Fintype.card V
    let δ := (N:ℝ)^(-a)
    let F := logPrice N k α a C * 2
    ∃ P : Settings, P.Ready b A α ∧ P.Sized b A α N δ ∧
      ∀ G : SimpleGraph V,
        ∃ T : Body P G (doubleBank (matrix G (vertexId V)).lists.neighbor)
            (Routes.matrixWires (vertexId V)) (matrixRaw G) (P.repetitions b A α N δ) b A α,
          ∀ (s t : V) (K : ℕ),
            T.Delivers s t K (2*(2*(N:ℝ)*N)) ⌈F * N * Real.sqrt K⌉₊
              (G.dist s t ≤ K ∧ ∃ p : G.Walk s t, Promise p b A α)
              (F * N * Real.sqrt (G.dist s t)) δ := by
  intro N δ F
  have hn : 1 ≤ N := Fintype.card_pos
  obtain ⟨P,h,hs,hall⟩ := matrix_price V hb hA ha ha' ha0 hc hbound
  obtain ⟨hd,h1⟩ := confidence_range hn ha0
  have hr := P.repetitions_pos b A α N hd h1
  refine ⟨P,h,hs,?_⟩
  intro G
  obtain ⟨T⟩ := P.body G (Routes.matrix_supplies G (vertexId V)) (P.repetitions b A α N δ) b A α
  refine ⟨T,?_⟩
  intro s t K
  have ht := hs.timer_le h hn ha0 ha hc hbound K (2*(2*(N:ℝ)*N))
  have he : logPrice N k α a C * Real.sqrt ((K:ℝ)*(2*(2*(N:ℝ)*N))) =
      F*N*Real.sqrt K := by
    rw [list_root,Real.sqrt_mul (Nat.cast_nonneg _)]
    unfold F
    linear_combination logPrice N k α a C * 2 * Real.sqrt K *
      Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) N)
  rw [he] at ht
  exact T.deliver (fun _ => by unfold padded; positivity) hr (hb.trans hA)
    s t K _ ht (hall G s t K).2

end PathPrinting.Balls
