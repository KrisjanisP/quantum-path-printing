module

public import PathPrinting.Deficits
public import PathPrinting.Intervals

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical

/-- Increasing coordinates point away from the first pin. Individual
steps may point the other way. Only the aggregate loss is bounded. -/
structure Profile (g : ℕ → ℝ) (n : ℕ) (r : ℝ) : Prop where
  start : g 0 = 0
  finish : g n = r
  loss : ∀ i j : ℕ, i ≤ j → j ≤ n →
    (j:ℝ) - i - (n - r) ≤ g j - g i ∧ g j - g i ≤ (j:ℝ) - i

structure Internal (r lo w : ℝ) : Prop where
  wide : 64 ≤ w
  left : 0 ≤ lo
  right : lo+w ≤ r

/-- The crossing stays in the middle half, and its right end precedes
the first upward crossing of the upper threshold. -/
structure Passage (g : ℕ → ℝ) (n : ℕ) (r lo w : ℝ) (i j : ℕ) : Prop where
  lt : i < j
  stop : j ≤ n
  middle : ∀ k, i ≤ k → k ≤ j → lo + w/4 ≤ g k ∧ g k ≤ lo + 3*w/4
  early : ∀ k, k ≤ j → g k < lo + 3*w/4
  drop : w/4 ≤ g j - g i
  length : (j:ℝ) - i ≤ w/2 + (n - r)

/-- A genuine endpoint has both a path position and an accurate
reading inside the tested band. The converse is not assumed. -/
def Hit (g : ℕ → ℝ) (n : ℕ) (lo w : ℝ) (i : ℕ) : Prop :=
  i ≤ n ∧ ∃ a : ℝ, |a - g i| ≤ w/8 ∧ lo ≤ a ∧ a ≤ lo+w

variable {g : ℕ → ℝ} {n i j : ℕ} {r lo w : ℝ}

theorem Hit.bounds (h : Hit g n lo w i) :
    lo - w/8 ≤ g i ∧ g i ≤ lo+w+w/8 := by
  obtain ⟨_,a,he,hl,hr⟩ := h
  obtain ⟨_,_⟩ := abs_le.mp he
  constructor <;> linarith

theorem Passage.accepts (h : Passage g n r lo w i j) {k : ℕ}
    (hi : i ≤ k) (hj : k ≤ j) {a : ℝ} (ha : |a - g k| ≤ w/8) :
    lo ≤ a ∧ a ≤ lo+w := by
  obtain ⟨_,_⟩ := h.middle k hi hj
  obtain ⟨_,_⟩ := abs_le.mp ha
  constructor <;> linarith

theorem Passage.before {u s t : ℕ} {b : ℝ}
    (h : Passage g n r lo w i j) (h' : Passage g u r b w s t)
    (hw : 0 ≤ w) (hb : lo+w ≤ b) : j < s := by
  by_contra! hle
  linarith [h.early s hle, (h'.middle s le_rfl h'.lt.le).1]

end PathPrinting.Electrical
