module

public import PathPrinting.LongRates

@[expose] public section
namespace PathPrinting.Hidden.Rail

theorem name_pins {V : Type} [Fintype V] {n K : ℕ} (hk : K < n) (hp : 0 < K)
    (size : Fintype.card V ≤ n) (s t : V) (hne : s ≠ t) :
    ∃ f : V ↪ Fin n, f s = first hk ∧ f t = last hk := by
  classical
  obtain ⟨e⟩ : Nonempty (V ↪ Fin n) :=
    Function.Embedding.nonempty_of_card_le (by simpa using size)
  let g : V ↪ Fin n := e.trans (Equiv.swap (e s) (first hk)).toEmbedding
  have gs : g s = first hk := by simp [g]
  have hgt : first hk ≠ g t := by
    intro h
    apply hne
    apply g.injective
    exact gs.trans h
  have hfl : first hk ≠ last hk := by
    intro h
    have := congrArg Fin.val h
    simp [first, last] at this
    omega
  refine ⟨g.trans (Equiv.swap (g t) (last hk)).toEmbedding, ?_, ?_⟩
  · change Equiv.swap (g t) (last hk) (g s) = first hk
    rw [gs, Equiv.swap_apply_of_ne_of_ne hgt hfl]
  · change Equiv.swap (g t) (last hk) (g t) = last hk
    exact Equiv.swap_apply_left _ _

end PathPrinting.Hidden.Rail
