module

public import PathPrinting.BallTuning

@[expose] public section
noncomputable section
namespace PathPrinting.Balls
open SimpleGraph Slots Paid Forest
variable {b A k : ℕ} {a α M C : ℝ}

/-- Public cap at K and M. On the success event the charge uses the
actual distance and the actual source-zone mass, even for a loose M. -/
theorem bank_price (V : Type) [Fintype V] [LinearOrder V] [Nonempty V]
    (hb : 1 ≤ b) (hA : b ≤ A) (ha : 0 < α) (ha' : α ≤ 1) (ha0 : 0 ≤ a)
    (hc : 0 ≤ C) (hbound : (A:ℝ) ≤ C*(widthLog (Fintype.card V):ℝ)^k)
    (hm : M ≤ 2*(Fintype.card V:ℝ)^2) :
    let N := Fintype.card V
    let δ := (N:ℝ)^(-a)
    let F := logPrice N k α a C
    ∃ P : Settings, P.Ready b A α ∧ P.Sized b A α N δ ∧
      ∀ (G : SimpleGraph V) (s t : V) (c : V → ℕ) (B : Bank V c) (K : ℕ),
        let W := OnePin.mass (cut G s (weight c))
        let law := P.bankLaw B G b A α s t K M δ
        Bound law ⌈F * Real.sqrt ((K:ℝ)*(2*M))⌉₊ ∧
        (CoversGraph B G ∧ (∀ v, 1 ≤ c v) ∧ W ≤ M ∧ G.dist s t ≤ K ∧
          (∃ p : G.Walk s t, Promise p b A α) →
          Meets law (Printed G s t) (F * Real.sqrt ((G.dist s t:ℝ)*(2*W))) δ) := by
  intro N δ F
  have hn : 1 ≤ N := Fintype.card_pos
  obtain ⟨P,h,hγ,_,hp,hall⟩ := ball_bank V hb hA ha ha' M δ (confidence_range hn ha0).1
  obtain ⟨hs,he⟩ := hp.logarithmic hγ hb hA ha ha' hn ha0 (by linarith) hc hbound
  refine ⟨P,h,hs,?_⟩
  intro G s t c B K W law
  obtain ⟨hcap,hok⟩ := hall G s t c B K
  apply widen_invoice (by positivity) (by positivity) he
  exact ⟨hcap,fun q => hok q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2⟩

end PathPrinting.Balls
