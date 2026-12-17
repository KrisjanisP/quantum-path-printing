module

public import PathPrinting.Graft

@[expose] public section
noncomputable section
namespace PathPrinting.Recipe

open scoped Classical
variable {P : Pricing} {X Y : Type}

theorem Covered.mono {t : Recipe P X} {W U : Finset (Recipe P X)}
    (h : t.Covered W) (hs : W ⊆ U) : t.Covered U := by
  induction t with
  | stop x => exact hs h
  | reserve w t ih => exact ⟨hs h.1, ih h.2⟩
  | ask p w ok k ih => exact ⟨hs h.1, fun x hx => ih x (h.2 x hx)⟩

theorem Covered.rename {t : Recipe P X} {W : Finset (Recipe P X)}
    (h : t.Covered W) (g : X → Y) :
    (t.rename g).Covered (W.image (Recipe.rename g)) := by
  induction t with
  | stop x => exact Finset.mem_image.mpr ⟨_, h, rfl⟩
  | reserve w t ih => exact ⟨Finset.mem_image.mpr ⟨_, h.1, rfl⟩, ih h.2⟩
  | ask p w ok k ih =>
    exact ⟨Finset.mem_image.mpr ⟨_, h.1, rfl⟩, fun x hx => ih x (h.2 x hx)⟩

def spliceResidual (f : X → Recipe P Y) : Recipe P (Option X) → ℕ → Recipe P (Option Y)
  | .stop none, _ => .stop none
  | .stop (some x), b => (f x).trim b
  | .reserve w t, b => .reserve w (spliceResidual f t (b-w))
  | .ask p w ok k, b => .ask p w ok (fun x => spliceResidual f (k x) (b-w))

def splicePool (W : Finset (Recipe P (Option X))) (f : X → Recipe P Y)
    (B : ℕ) : Finset (Recipe P (Option Y)) :=
  (W ×ˢ Finset.range B).image (fun z => spliceResidual f z.1 z.2)

theorem splicePool_card (W : Finset (Recipe P (Option X))) (f : X → Recipe P Y)
    (B : ℕ) : (splicePool W f B).card ≤ W.card * B := by
  simpa [splicePool, Finset.card_product] using
    (Finset.card_image_le (s := W ×ˢ Finset.range B)
      (f := fun z => spliceResidual f z.1 z.2))

theorem spliceResidual_trim (t : Recipe P X) (f : X → Recipe P Y) (m : ℕ) :
    spliceResidual f (t.trim m) m = (t.follow f).trim m := by
  induction t generalizing m with
  | stop x => rfl
  | reserve w t ih =>
    by_cases hw : w ≤ m <;> simp [trim, follow, spliceResidual, hw, ih]
  | ask p w ok k ih =>
    by_cases hw : w ≤ m <;> simp [trim, follow, spliceResidual, hw, ih]

private theorem spliceResidual_covered (r : Recipe P (Option X))
    (W : Finset (Recipe P (Option X))) (U : Finset (Recipe P (Option Y)))
    (f : X → Recipe P Y) (B b : ℕ) (h : r.Covered W)
    (hr : r.Within b) (hb : b < B)
    (hf : ∀ x, Recipe.stop (some x) ∈ W → ∀ c, c < B → ((f x).trim c).Covered U) :
    (spliceResidual f r b).Covered (splicePool W f B ∪ U) := by
  induction r generalizing b with
  | stop o =>
    cases o with
    | none =>
      apply Finset.mem_union_left
      exact Finset.mem_image.mpr ⟨(.stop none, b), Finset.mem_product.mpr
        ⟨h, Finset.mem_range.mpr hb⟩, rfl⟩
    | some x =>
      exact (hf x h b hb).mono (Finset.subset_union_right)
  | reserve w t ih =>
    refine ⟨Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(.reserve w t, b),
      Finset.mem_product.mpr ⟨h.1, Finset.mem_range.mpr hb⟩, rfl⟩), ?_⟩
    exact ih (b-w) h.2 hr.2 (by omega)
  | ask p w ok k ih =>
    refine ⟨Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(.ask p w ok k, b),
      Finset.mem_product.mpr ⟨h.1, Finset.mem_range.mpr hb⟩, rfl⟩), ?_⟩
    exact fun x hx => ih x (b-w) (h.2 x hx) (hr.2 x) (by omega)

theorem Covered.splice {t : Recipe P X} {W : Finset (Recipe P (Option X))}
    {U : Finset (Recipe P (Option Y))} {m B : ℕ} {f : X → Recipe P Y}
    (h : (t.trim m).Covered W) (hm : m < B)
    (hf : ∀ x, Recipe.stop (some x) ∈ W → ∀ b, b < B → ((f x).trim b).Covered U) :
    ((t.follow f).trim m).Covered (splicePool W f B ∪ U) := by
  rw [← spliceResidual_trim]
  exact spliceResidual_covered _ W U f B m h (trim_within t m) hm hf

end PathPrinting.Recipe
