module

public import PathPrinting.Intervals

@[expose] public section
namespace PathPrinting.Electrical
open SimpleGraph

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {x y : V}

noncomputable def noncentral (w : G.Walk x y) (c : ℝ) : Finset G.edgeSet := by
  classical
  exact Finset.univ.filter fun e =>
    ∃ k < w.length, e.val = s(w.getVert k, w.getVert (k + 1)) ∧
      ((↑(k + 1) : ℝ) < c * w.length ∨ (↑(w.length - k) : ℝ) < c * w.length)

theorem mem_noncentral (w : G.Walk x y) (c : ℝ) (e : G.edgeSet) :
    e ∈ noncentral w c ↔
      ∃ k < w.length, e.val = s(w.getVert k, w.getVert (k + 1)) ∧
        ((↑(k + 1) : ℝ) < c * w.length ∨ (↑(w.length - k) : ℝ) < c * w.length) := by
  classical
  simp [noncentral]

private theorem position_bound (w : G.Walk x y) (c : ℝ) (f : ℕ → ℕ)
    (hpos : ∀ k < w.length, 1 ≤ f k)
    (hinj : ∀ i < w.length, ∀ j < w.length, f i = f j → i = j) :
    (((by classical exact Finset.univ.filter fun e : G.edgeSet =>
      ∃ k < w.length, e.val = s(w.getVert k, w.getVert (k + 1)) ∧
        (↑(f k) : ℝ) < c * w.length) : Finset G.edgeSet).card : ℝ) ≤ ⌊c * w.length⌋₊ := by
  classical
  let S : Finset G.edgeSet := Finset.univ.filter fun e =>
    ∃ k < w.length, e.val = s(w.getVert k, w.getVert (k + 1)) ∧
      (↑(f k) : ℝ) < c * w.length
  have witness : ∀ e ∈ S, ∃ k < w.length,
      e.val = s(w.getVert k, w.getVert (k + 1)) ∧
        (↑(f k) : ℝ) < c * w.length := by
    intro e he
    simpa [S] using he
  let pick : G.edgeSet → ℕ := fun e => if h : e ∈ S then Classical.choose (witness e h) else 0
  have hpick : ∀ e ∈ S, pick e < w.length ∧
      e.val = s(w.getVert (pick e), w.getVert (pick e + 1)) ∧
        (↑(f (pick e)) : ℝ) < c * w.length := by
    intro e he
    simpa [pick, he] using Classical.choose_spec (witness e he)
  have hcard : S.card ≤ (Finset.Icc 1 ⌊c * w.length⌋₊).card := by
    apply Finset.card_le_card_of_injOn (fun e => f (pick e))
    · intro e he
      obtain ⟨hk, _, hlt⟩ := hpick e he
      exact Finset.mem_Icc.mpr ⟨hpos _ hk, Nat.le_floor (le_of_lt hlt)⟩
    · intro a ha b hb hab
      obtain ⟨hka, hea, _⟩ := hpick a ha
      obtain ⟨hkb, heb, _⟩ := hpick b hb
      have hk := hinj _ hka _ hkb hab
      apply Subtype.ext
      rw [hea, heb, hk]
  have : S.card ≤ ⌊c * w.length⌋₊ := by
    simpa [Nat.card_Icc] using hcard
  exact_mod_cast this

theorem noncentral_card (w : G.Walk x y) (c : ℝ) (hc : 0 ≤ c) :
    ((noncentral w c).card : ℝ) ≤ 2 * c * w.length := by
  classical
  let A : Finset G.edgeSet := Finset.univ.filter fun e =>
    ∃ k < w.length, e.val = s(w.getVert k, w.getVert (k + 1)) ∧
      (↑(k + 1) : ℝ) < c * w.length
  let B : Finset G.edgeSet := Finset.univ.filter fun e =>
    ∃ k < w.length, e.val = s(w.getVert k, w.getVert (k + 1)) ∧
      (↑(w.length - k) : ℝ) < c * w.length
  have hA : (A.card : ℝ) ≤ ⌊c * w.length⌋₊ := by
    apply position_bound w c (fun k => k + 1)
    · intro k hk; omega
    · intro i hi j hj h; omega
  have hB : (B.card : ℝ) ≤ ⌊c * w.length⌋₊ := by
    apply position_bound w c (fun k => w.length - k)
    · intro k hk; omega
    · intro i hi j hj h; omega
  have hsub : noncentral w c ⊆ A ∪ B := by
    intro e he
    obtain ⟨k, hk, heq, h | h⟩ := (mem_noncentral w c e).mp he
    · simp only [Finset.mem_union, A, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Or.inl ⟨k, hk, heq, h⟩
    · simp only [Finset.mem_union, B, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Or.inr ⟨k, hk, heq, h⟩
  have hcount : ((noncentral w c).card : ℝ) ≤ (A.card : ℝ) + B.card := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le A B)
  have hf : (⌊c * w.length⌋₊ : ℝ) ≤ c * w.length :=
    Nat.floor_le (mul_nonneg hc (Nat.cast_nonneg _))
  linarith

end PathPrinting.Electrical
