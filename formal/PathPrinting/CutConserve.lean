module

public import PathPrinting.CutSpan
public import PathPrinting.SpanCost

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open Locality
open scoped BigOperators
variable {V : Type} {v : ℕ → V} {i k n : ℕ} {d : List (Visit V)} {J : List (Span n)}

theorem Placed.nodup (h : Placed v i k d J) : J.Nodup := by
  apply h.order.imp
  intro a b hab he
  subst b
  exact (Nat.not_le_of_gt a.lt) hab

theorem Placed.separate (h : Placed v i k d J) : Separate J.toFinset := by
  classical
  have aux : ∀ (L : List (Span n)), L.Pairwise (fun a b => a.right ≤ b.left) →
      ∀ a ∈ L, ∀ b ∈ L, a ≠ b → a.right ≤ b.left ∨ b.right ≤ a.left := by
    intro L hL
    induction hL with
    | nil => simp
    | @cons a L ha hp ih =>
      intro x hx y hy hxy
      simp only [List.mem_cons] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact (hxy rfl).elim
      · exact Or.inl (ha y hy)
      · exact Or.inr (ha x hx)
      · exact ih x hx y hy hxy
  intro a ha b hb hab
  exact aux J h.order a (List.mem_toFinset.mp ha) b (List.mem_toFinset.mp hb) hab

theorem Placed.sum (h : Placed v i k d J) (p : Visit V → ℝ) (g : Span n → ℝ)
    (he : ∀ t ∈ d, ∀ I ∈ J, Visit.atSpan v t I → g I = p t) :
    ∑ I ∈ J.toFinset, g I = (d.map p).sum := by
  rw [List.sum_toFinset g h.nodup]
  have aux : ∀ {d : List (Visit V)} {J : List (Span n)},
      List.Forall₂ (Visit.atSpan v) d J →
      (∀ t ∈ d, ∀ I ∈ J, Visit.atSpan v t I → g I = p t) →
      (J.map g).sum = (d.map p).sum := by
    intro d J hm
    induction hm with
    | nil => simp
    | @cons t I d J ht hm ih =>
      intro he
      simp only [List.map_cons, List.sum_cons]
      rw [he t (by simp) I (by simp) ht]
      congr 1
      apply ih
      intro t ht I hI hti
      exact he t (by simp [ht]) I (by simp [hI]) hti
  exact aux h.matchesAt he

theorem Placed.width (h : Placed v i k d J) :
    ∑ I ∈ J.toFinset, I.len = (d.map Visit.width).sum := by
  rw [List.sum_toFinset _ h.nodup]
  have aux : ∀ {d : List (Visit V)} {J : List (Span n)},
      List.Forall₂ (Visit.atSpan v) d J →
      (J.map Span.len).sum = (d.map Visit.width).sum := by
    intro d J hm
    induction hm with
    | nil => simp
    | cons ht hm ih => simp only [List.map_cons, List.sum_cons, ht.2.2, ih]
  exact aux h.matchesAt

theorem Placed.transfer {α : Type} [Nonempty α] (h : Placed v i k d J)
    (f : Visit V → α) : ∃ g : Span n → α,
    (∀ I ∈ J.toFinset, ∃ t ∈ d, Visit.atSpan v t I ∧ g I = f t) ∧
      J.map g = d.map f := by
  classical
  have aux : ∀ {d : List (Visit V)} {J : List (Span n)},
      List.Forall₂ (Visit.atSpan v) d J → J.Nodup →
      ∃ g : Span n → α,
        (∀ I ∈ J, ∃ t ∈ d, Visit.atSpan v t I ∧ g I = f t) ∧
        J.map g = d.map f := by
    intro d J hm
    induction hm with
    | nil =>
      intro _
      exact ⟨fun _ => Classical.choice ‹Nonempty α›, by simp, rfl⟩
    | @cons t I d J ht hm ih =>
      intro hn
      have hn' := List.nodup_cons.mp hn
      obtain ⟨g,hg,hmap⟩ := ih hn'.2
      let g' := fun K => if K = I then f t else g K
      have hg' : ∀ K ∈ J, g' K = g K := by
        intro K hK
        simp [g', ne_of_mem_of_not_mem hK hn'.1]
      refine ⟨g', ?_, ?_⟩
      · intro K hK
        rcases List.mem_cons.mp hK with rfl | hK
        · exact ⟨t, by simp, ht, by simp [g']⟩
        · obtain ⟨u,hu,huI,hug⟩ := hg K hK
          exact ⟨u, by simp [hu], huI, (hg' K hK).trans hug⟩
      · simp only [List.map_cons]
        rw [show g' I = f t by simp [g'], List.map_congr_left hg', hmap]
  obtain ⟨g,hg,hmap⟩ := aux h.matchesAt h.nodup
  exact ⟨g, fun I hI => hg I (List.mem_toFinset.mp hI), hmap⟩

end PathPrinting.Electrical
