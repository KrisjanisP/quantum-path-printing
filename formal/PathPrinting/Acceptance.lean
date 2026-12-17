module

public import PathPrinting.Marginals
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

namespace PathPrinting.Switch

open scoped Pointwise

abbrev Quad := (ℕ × ℕ) × (ℕ × ℕ)
abbrev Connector := ℕ × (ℕ × ℕ)

def totals (q : ℕ) : Finset ℕ := Finset.range (2*q+1)

def connectors (q : ℕ) : Finset Connector := totals q ×ˢ (J q ×ˢ J q)

def validConnectors (q : ℕ) : Finset Connector :=
  (connectors q).filter (fun x =>
    x.2.1 ≤ x.1 ∧ x.1 ≤ x.2.1+q ∧
    x.2.2 ≤ 2*q-x.1 ∧ 2*q-x.1 ≤ x.2.2+q)

def allTotals (q : ℕ) : Finset Quad :=
  (totals q ×ˢ totals q) ×ˢ (totals q ×ˢ totals q)

def validTotals (q : ℕ) (r : Quad) : Finset Quad :=
  (Finset.Icc r.1.1 (r.1.1+q) ×ˢ Finset.Icc r.1.2 (r.1.2+q)) ×ˢ
  (Finset.Icc r.2.1 (r.2.1+q) ×ˢ Finset.Icc r.2.2 (r.2.2+q))

def allArmChoices (q : ℕ) : Finset (Σ _ : Quad, Quad) :=
  (arms q).sigma (fun _ => allTotals q)

def validArmChoices (q : ℕ) : Finset (Σ _ : Quad, Quad) :=
  (arms q).sigma (validTotals q)

def allJoint (q : ℕ) : Finset (Connector × (Σ _ : Quad, Quad)) :=
  connectors q ×ˢ allArmChoices q

def validJoint (q : ℕ) : Finset (Connector × (Σ _ : Quad, Quad)) :=
  validConnectors q ×ˢ validArmChoices q

lemma validConnectors_card (q : ℕ) : (validConnectors q).card = (arms q).card := by
  apply Finset.card_bij (fun x _ => ((x.2.1, x.1-x.2.1), (x.2.2, 2*q-x.1-x.2.2)))
  · intro x hx
    simp only [validConnectors, connectors, totals, J, arms, Finset.mem_filter,
      Finset.mem_product, Finset.mem_range] at hx ⊢
    omega
  · intro x hx y hy hxy
    simp only [validConnectors, connectors, totals, J, Finset.mem_filter,
      Finset.mem_product, Finset.mem_range] at hx hy
    rcases x with ⟨a,b,c⟩
    rcases y with ⟨d,e,f⟩
    simp only [Prod.mk.injEq] at hxy ⊢
    dsimp at *
    omega
  · intro x hx
    simp only [arms, J, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx
    refine ⟨(x.1.1+x.1.2, x.1.1, x.2.1), ?_, ?_⟩
    · simp only [validConnectors, connectors, totals, J, Finset.mem_filter,
        Finset.mem_product, Finset.mem_range]
      omega
    · rcases x with ⟨⟨a,b⟩,⟨c,d⟩⟩
      simp only [Prod.mk.injEq] at hx ⊢
      simp only [true_and]
      constructor <;> omega

/-- Offsets in `J` translate independently to the four admissible total lengths. -/
def offsets (q : ℕ) : Finset Quad := (J q ×ˢ J q) ×ˢ (J q ×ˢ J q)

lemma validTotals_translate (q : ℕ) (r : Quad) :
    (offsets q).card = (validTotals q r).card := by
  apply Finset.card_bij (fun x _ =>
    ((r.1.1+x.1.1, r.1.2+x.1.2), (r.2.1+x.2.1, r.2.2+x.2.2)))
  · intro x hx
    simp only [offsets, J, Finset.mem_product, Finset.mem_range] at hx
    simp only [validTotals, Finset.mem_product, Finset.mem_Icc]
    omega
  · intro x hx y hy hxy
    rcases x with ⟨⟨a,b⟩,⟨c,d⟩⟩
    rcases y with ⟨⟨e,f⟩,⟨g,h⟩⟩
    simp only [Prod.mk.injEq] at hxy ⊢
    omega
  · intro x hx
    simp only [validTotals, Finset.mem_product, Finset.mem_Icc] at hx
    refine ⟨((x.1.1-r.1.1, x.1.2-r.1.2), (x.2.1-r.2.1, x.2.2-r.2.2)), ?_, ?_⟩
    · simp only [offsets, J, Finset.mem_product, Finset.mem_range]
      omega
    · rcases x with ⟨⟨a,b⟩,⟨c,d⟩⟩
      simp only [Prod.mk.injEq] at hx ⊢
      constructor <;> constructor <;> omega

lemma validTotals_card (q : ℕ) (r : Quad) : (validTotals q r).card = (q+1)^4 := by
  rw [← validTotals_translate]
  simp [offsets, J]
  ring

lemma allTotals_card (q : ℕ) : (allTotals q).card = (2*q+1)^4 := by
  simp [allTotals, totals]
  ring

lemma validTotals_subset (q : ℕ) {r : Quad} (hr : r ∈ arms q) :
    validTotals q r ⊆ allTotals q := by
  intro x hx
  simp only [arms, J, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hr
  simp only [validTotals, Finset.mem_product, Finset.mem_Icc] at hx
  simp only [allTotals, totals, Finset.mem_product, Finset.mem_range]
  omega

lemma validJoint_subset (q : ℕ) : validJoint q ⊆ allJoint q := by
  intro x hx
  simp only [validJoint, allJoint, Finset.mem_product] at hx ⊢
  constructor
  · exact (Finset.mem_filter.mp hx.1).1
  · simp only [validArmChoices, allArmChoices, Finset.mem_sigma] at hx ⊢
    exact ⟨hx.2.1, validTotals_subset q hx.2.1 hx.2.2⟩

lemma allJoint_card (q : ℕ) :
    (allJoint q).card = (2*q+1)*(q+1)^2 * (arms q).card * (2*q+1)^4 := by
  simp [allJoint, connectors, totals, J, allArmChoices, allTotals_card,
    Finset.card_sigma, pow_two]
  ring

lemma validJoint_card (q : ℕ) :
    (validJoint q).card = (arms q).card * ((arms q).card * (q+1)^4) := by
  simp [validJoint, validConnectors_card, validArmChoices, Finset.card_sigma,
    validTotals_card]

lemma acceptance_fraction (q : ℕ) :
    ((validJoint q).card : ℝ) / ((allJoint q).card : ℝ) = rho q := by
  rw [validJoint_card, allJoint_card, arms_card]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
  unfold rho
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  have hs : (S q : ℝ) ≠ 0 := by
    have := arms_card_pos q
    rw [arms_card] at this
    exact_mod_cast (ne_of_gt this)
  field_simp

lemma acceptance_at_least (q : ℕ) :
    (1 : ℝ)/64 ≤ ((validJoint q).card : ℝ) / ((allJoint q).card : ℝ) := by
  rw [acceptance_fraction]
  exact rho_lower q

end PathPrinting.Switch
