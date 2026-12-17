module

public import PathPrinting.TableKernel

@[expose] public section
noncomputable section
namespace PathPrinting.Balls
open Physical Paid Forest Slots

variable {b A k : ℕ} {α a C M : ℝ}

theorem stacked_bank (V : Type) [Fintype V] [LinearOrder V] [Nonempty V]
    (hb : 1 ≤ b) (hA : b ≤ A) (ha : 0 < α) (ha' : α ≤ 1) (ha0 : 0 ≤ a)
    (hc : 0 ≤ C) (hbound : (A:ℝ) ≤ C*(widthLog (Fintype.card V):ℝ)^k)
    (hm : M ≤ 2*(Fintype.card V:ℝ)^2) :
    let N := Fintype.card V
    let δ := (N:ℝ)^(-a)
    let F := logPrice N k α a C
    ∃ P : Settings, P.Ready b A α ∧ P.Sized b A α N δ ∧ P.Storage V b A α ∧
      ∀ (G : SimpleGraph V) (c : V → ℕ) (B : Bank V c) (U : Type) (w : ℕ)
        (R : Routes V U c w) (O : U → Word w) (hpos : ∀ v, 0 < c v),
        Routes.Supplies R O B →
        ∃ E : P.Printer G (doubleBank B) (Routes.double R hpos) O
            (P.repetitions b A α N δ) b A α,
          ∀ (s t : V) (K : ℕ),
            let W := OnePin.mass (cut G s (weight c))
            E.Delivers s t K (2*M) ⌈F * Real.sqrt ((K:ℝ)*(2*M))⌉₊
              (CoversGraph B G ∧ W ≤ M ∧ G.dist s t ≤ K ∧
                ∃ p : G.Walk s t, Promise p b A α)
              (F * Real.sqrt ((G.dist s t:ℝ)*(2*W))) δ := by
  intro N δ F
  have hn : 1 ≤ N := Fintype.card_pos
  obtain ⟨P,h,hs,hall⟩ := online_bank V hb hA ha ha' ha0 hc hbound hm
  obtain ⟨hd,h1⟩ := confidence_range hn ha0
  have hr := P.repetitions_pos b A α N hd h1
  refine ⟨P,h,hs,hs.storage hn hb hA ha ha',?_⟩
  intro G c B U w R O hpos hO
  obtain ⟨T,old⟩ := hall G c B U w R O hpos hO
  obtain ⟨E⟩ := P.printer G (hO.double hpos) (P.repetitions b A α N δ) b A α
  refine ⟨E,?_⟩
  intro s t K
  exact (old s t K).rebuild (fun v => Nat.mul_pos (by decide) (hpos v)) hr (hb.trans hA) E

end PathPrinting.Balls
