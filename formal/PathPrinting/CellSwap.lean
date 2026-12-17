module

public import PathPrinting.FiniteTrial

@[expose] public section

namespace PathPrinting

theorem resample {D X : Type} (m : PMF D) (p : PMF X)
    (get : D → X) (put : X → D → D)
    (hget : ∀ x d, get (put x d) = x)
    (hput : ∀ x d, put (get d) (put x d) = d)
    (hw : ∀ x d, p (get d) * m (put x d) = p x * m d) :
    p.bind (fun x => m.map (put x)) = m := by
  classical
  let e : X × D ≃ X × D :=
    { toFun := fun z => (get z.2, put z.1 z.2)
      invFun := fun z => (get z.2, put z.1 z.2)
      left_inv := fun ⟨x, d⟩ => Prod.ext (hget x d) (hput x d)
      right_inv := fun ⟨x, d⟩ => Prod.ext (hget x d) (hput x d) }
  let q : PMF (X × D) := p.bind (fun x => m.map (Prod.mk x))
  have hq (x : X) (d : D) : q (x, d) = p x * m d := by
    simp only [q, PMF.bind_apply, PMF.map_apply]
    rw [tsum_eq_single x]
    · simp
    · intro y hy
      simp [Ne.symm hy]
  have he (z : X × D) : q (e z) = q z := by
    rcases z with ⟨x, d⟩
    exact (hq _ _).trans ((hw x d).trans (hq _ _).symm)
  have hmap : q.map e = q := by
    ext z
    rw [PMF.map_apply, tsum_eq_single (e.symm z)]
    · simp only [e.apply_symm_apply, ↓reduceIte]
      simpa using (he (e.symm z)).symm
    · intro a ha
      have : z ≠ e a := by
        intro hz
        apply ha
        exact ((e.symm_apply_eq).2 hz).symm
      simp [this]
  have hproj : q.map Prod.snd = m := by
    simp only [q, PMF.map_bind, PMF.map_comp]
    simp only [Function.comp_def]
    change p.bind (fun _ => m.map id) = m
    rw [PMF.map_id, PMF.bind_const]
  calc
    p.bind (fun x => m.map (put x)) =
        (q.map e).map Prod.snd := by
          simp only [q, PMF.map_comp, PMF.map_bind]
          rfl
    _ = m := by rw [hmap, hproj]

end PathPrinting
