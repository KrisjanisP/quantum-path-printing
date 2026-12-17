module

public import PathPrinting.ReversibleBasis
public import PathPrinting.SwapQuery
public import PathPrinting.AnswerTape

@[expose] public section
noncomputable section
namespace PathPrinting.Deferred

abbrev Device (W : Type) (w : ℕ) := EuclideanSpace ℂ (W × Physical.Word w)

/-- XOR the selected answer into the target word, leaving the work index unchanged. -/
def xorAnswer {W A C : Type} [Fintype W] {w : ℕ}
    (code : C → W → A → Physical.Word w) (s : C) (a : A) :
    Device W w ≃ₗᵢ[ℂ] Device W w :=
  Ripple.permute_unitary <| Function.Involutive.toPerm
    (fun z => (z.1, Physical.xorWord z.2 (code s z.1 a)))
    (fun z => Prod.ext rfl (Physical.xor_cancel z.2 (code s z.1 a)))

variable {W A C : Type} [Fintype W] {w : ℕ}

theorem xor_apply (code : C → W → A → Physical.Word w) (s : C) (a : A)
    (v : Device W w) (k : W) (b : Physical.Word w) :
    xorAnswer code s a v (k, b) = v (k, Physical.xorWord b (code s k a)) := by
  unfold xorAnswer
  exact Ripple.permute_unitary_apply _ v _

theorem xor_twice (code : C → W → A → Physical.Word w) (s : C) (a : A)
    (v : Device W w) :
    xorAnswer code s a (xorAnswer code s a v) = v := by
  apply PiLp.ext
  rintro ⟨k, b⟩
  change xorAnswer code s a (xorAnswer code s a v) (k, b) = v (k, b)
  rw [xor_apply, xor_apply, Physical.xor_cancel]

theorem xor_uniform (code : C → W → A → Physical.Word w) (s : C) (a : A)
    (v : Device W w) (h : ∀ k b c, v (k, b) = v (k, c)) :
    xorAnswer code s a v = v := by
  apply PiLp.ext
  rintro ⟨k, b⟩
  change xorAnswer code s a v (k, b) = v (k, b)
  rw [xor_apply]
  exact h k _ b

end PathPrinting.Deferred
