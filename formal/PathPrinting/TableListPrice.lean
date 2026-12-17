module

public import PathPrinting.TableKernel

@[expose] public section
noncomputable section
namespace PathPrinting.Balls
open Physical

variable {b A k : ℕ} {a α C : ℝ}

/-- The list implementation uses one printer and bounded stack storage. -/
theorem stacked_list (V : Type) [Fintype V] [LinearOrder V] (D : ℕ)
    (hD : 0 < D) (hDN : D ≤ Fintype.card V)
    (hb : 1 ≤ b) (hA : b ≤ A) (ha : 0 < α) (ha' : α ≤ 1) (ha0 : 0 ≤ a)
    (hc : 0 ≤ C) (hbound : (A:ℝ) ≤ C*(widthLog (Fintype.card V):ℝ)^k) :
    let N := Fintype.card V
    let δ := (N:ℝ)^(-a)
    let F := logPrice N k α a C * (2*Real.sqrt D)
    ∃ P : Settings, P.Ready b A α ∧ P.Sized b A α N δ ∧ P.Storage V b A α ∧
      ∀ (G : SimpleGraph V) (L : Lists G (Nat.clog 2 D)) (u : ℕ) (label : V ↪ Word u),
        ∃ E : P.Printer G (doubleBank L.neighbor) (Routes.listWires label (Nat.clog 2 D))
            (L.raw label) (P.repetitions b A α N δ) b A α,
          ∀ (s t : V) (K : ℕ),
            E.Delivers s t K (2*(2*(D:ℝ)*N)) ⌈F * Real.sqrt ((N:ℝ)*K)⌉₊
              (G.dist s t ≤ K ∧ ∃ p : G.Walk s t, Promise p b A α)
              (F * Real.sqrt ((N:ℝ)*G.dist s t)) δ := by
  intro N δ F
  have hn : 1 ≤ N := hD.trans_le hDN
  obtain ⟨P,h,hs,old⟩ := online_list V D hD hDN hb hA ha ha' ha0 hc hbound
  obtain ⟨hd,h1⟩ := confidence_range hn ha0
  have hr := P.repetitions_pos b A α N hd h1
  refine ⟨P,h,hs,hs.storage hn hb hA ha ha',?_⟩
  intro G L u label
  obtain ⟨T,old⟩ := old G L u label
  obtain ⟨E⟩ := P.printer G (Routes.list_supplies label L) (P.repetitions b A α N δ) b A α
  refine ⟨E,?_⟩
  intro s t K
  exact (old s t K).rebuild (fun _ => by unfold padded; positivity) hr (hb.trans hA) E

end PathPrinting.Balls
