module

public import PathPrinting.ReversibleBasis

@[expose] public section
noncomputable section
namespace PathPrinting.Ripple

variable {I J R H : Type} [Zero H]

theorem inject_outside (e : I ↪ J) (v : I → H) (j : J)
    (h : ¬∃ i, e i = j) : inject e v j = 0 := by
  exact Function.extend_apply' _ _ _ h

theorem inject_trans (e : I ↪ J) (f : J ↪ R) (v : I → H) :
    inject f (inject e v) = inject (e.trans f) v := by
  funext r
  by_cases hr : ∃ j, f j = r
  · obtain ⟨j, rfl⟩ := hr
    rw [inject_apply]
    by_cases hj : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := hj
      exact (inject_apply e v i).trans (inject_apply (e.trans f) v i).symm
    · rw [inject_outside e v j hj, inject_outside]
      rintro ⟨i, hi⟩
      exact hj ⟨i, f.injective hi⟩
  · rw [inject_outside f (inject e v) r hr, inject_outside]
    rintro ⟨i, hi⟩
    exact hr ⟨e i, hi⟩

theorem permute_between (e f : I ↪ J) (p : Equiv.Perm J)
    (h : ∀ i, p (e i) = f i) (x : I → H) :
    permute p (inject e x) = inject f x := by
  funext j
  by_cases hj : ∃ i, f i = j
  · obtain ⟨i, rfl⟩ := hj
    have hp : p.symm (f i) = e i := by
      rw [← h i, p.symm_apply_apply]
    simp [permute, hp, inject_apply]
  · have hp : ¬ ∃ i, e i = p.symm j := by
      rintro ⟨i, hi⟩
      apply hj
      refine ⟨i, ?_⟩
      rw [← h i, hi, p.apply_symm_apply]
    exact (inject_outside e x (p.symm j) hp).trans
      (inject_outside f x j hj).symm

theorem inject_injective (e : I ↪ J) : Function.Injective (inject (H := H) e) := by
  intro v w h
  funext i
  simpa only [inject_apply] using congrFun h (e i)

end PathPrinting.Ripple
