module

public import PathPrinting.BandEstimate

@[expose] public section
namespace PathPrinting.Electrical.Board

/-- Three numerator-denominator pairs. -/
abbrev Terms := (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)

def Proper (b : ℕ) (t : Terms) : Prop :=
  let ((n₁, d₁), (n₂, d₂), (n₃, d₃)) := t
  (0 < d₁ ∧ n₁ ≤ d₁ ∧ d₁ ≤ b) ∧
    (0 < d₂ ∧ n₂ ≤ d₂ ∧ d₂ ≤ b) ∧
    (0 < d₃ ∧ n₃ ≤ d₃ ∧ d₃ ≤ b)

/-- Separate the positive and negative numerator terms over a common denominator. -/
def position (t : Terms) : ℕ × ℕ × ℕ :=
  let ((n₁, d₁), (n₂, d₂), (n₃, d₃)) := t
  (n₁*d₂*d₃ + n₂*d₁*d₃, n₃*d₁*d₂, 2*d₁*d₂*d₃)

noncomputable def levelAt (H : ℝ) (t : Terms) : ℝ :=
  let ((n₁, d₁), (n₂, d₂), (n₃, d₃)) := t
  (H*((n₁ : ℝ)/d₁) + H*((n₂ : ℝ)/d₂) - H*((n₃ : ℝ)/d₃))/2

def side (t u : Terms) : ℕ :=
  (position t).1 * (position u).2.2 + (position u).2.1 * (position t).2.2

def before (t u : Terms) : Bool := decide (side t u < side u t)

private theorem position_den_pos {b : ℕ} {t : Terms} (ht : Proper b t) :
    0 < ((position t).2.2 : ℝ) := by
  rcases t with ⟨⟨n₁, d₁⟩, ⟨n₂, d₂⟩, ⟨n₃, d₃⟩⟩
  rcases ht with ⟨⟨h₁, _, _⟩, ⟨h₂, _, _⟩, ⟨h₃, _, _⟩⟩
  change (0 : ℝ) < ↑(2*d₁*d₂*d₃)
  positivity

private theorem levelAt_eq {b : ℕ} {t : Terms} (ht : Proper b t) (H : ℝ) :
    levelAt H t = H * ((((position t).1 : ℝ) - (position t).2.1) / (position t).2.2) := by
  rcases t with ⟨⟨n₁, d₁⟩, ⟨n₂, d₂⟩, ⟨n₃, d₃⟩⟩
  rcases ht with ⟨⟨h₁, _, _⟩, ⟨h₂, _, _⟩, ⟨h₃, _, _⟩⟩
  have hd₁ : (d₁ : ℝ) ≠ 0 := by positivity
  have hd₂ : (d₂ : ℝ) ≠ 0 := by positivity
  have hd₃ : (d₃ : ℝ) ≠ 0 := by positivity
  simp only [levelAt, position]
  push_cast
  field_simp [hd₁, hd₂, hd₃]

theorem before_eq {b : ℕ} {t u : Terms} (ht : Proper b t) (hu : Proper b u)
    {H : ℝ} (hh : 0 < H) : before t u = decide (levelAt H t < levelAt H u) := by
  apply decide_eq_decide.mpr
  rw [levelAt_eq ht, levelAt_eq hu, mul_lt_mul_iff_right₀ hh,
    div_lt_div_iff₀ (position_den_pos ht) (position_den_pos hu)]
  rw [← Nat.cast_lt (α := ℝ)]
  unfold side
  push_cast
  simp only [sub_mul, sub_lt_sub_iff]

private theorem mul3_le_cube {a c d b : ℕ} (ha : a ≤ b) (hc : c ≤ b) (hd : d ≤ b) :
    a*c*d ≤ b^3 := by
  simpa only [pow_succ, pow_zero, one_mul] using Nat.mul_le_mul (Nat.mul_le_mul ha hc) hd

private theorem position_le {b : ℕ} {t : Terms} (ht : Proper b t) :
    (position t).1 ≤ 2*b^3 ∧ (position t).2.1 ≤ b^3 ∧ (position t).2.2 ≤ 2*b^3 := by
  rcases t with ⟨⟨n₁, d₁⟩, ⟨n₂, d₂⟩, ⟨n₃, d₃⟩⟩
  rcases ht with ⟨⟨_, hn₁, hd₁⟩, ⟨_, hn₂, hd₂⟩, ⟨_, hn₃, hd₃⟩⟩
  refine ⟨?_, mul3_le_cube (hn₃.trans hd₃) hd₁ hd₂, ?_⟩
  · change n₁*d₂*d₃ + n₂*d₁*d₃ ≤ 2*b^3
    rw [two_mul]
    exact Nat.add_le_add (mul3_le_cube (hn₁.trans hd₁) hd₂ hd₃)
      (mul3_le_cube (hn₂.trans hd₂) hd₁ hd₃)
  · change 2*d₁*d₂*d₃ ≤ 2*b^3
    calc
      2*d₁*d₂*d₃ = 2*(d₁*d₂*d₃) := by ring
      _ ≤ _ := Nat.mul_le_mul_left 2 (mul3_le_cube hd₁ hd₂ hd₃)

theorem side_le {b : ℕ} {t u : Terms} (ht : Proper b t) (hu : Proper b u) :
    side t u ≤ 6*b^6 := by
  obtain ⟨hpt, _, hrt⟩ := position_le ht
  obtain ⟨_, hqu, hru⟩ := position_le hu
  calc
    side t u ≤ (2*b^3)*(2*b^3) + b^3*(2*b^3) :=
      Nat.add_le_add (Nat.mul_le_mul hpt hru) (Nat.mul_le_mul hqu hrt)
    _ = 6*b^6 := by ring

end PathPrinting.Electrical.Board
