module

public import PathPrinting.BallScore
public import PathPrinting.BypassScale

@[expose] public section

namespace PathPrinting.Electrical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {x y : V}

def BypassValue (G : SimpleGraph V) (x y : V) (r : Option ℝ) : Prop :=
  match r with
  | none => ¬ G.Reachable x y
  | some v => GraphFlow.IsResistance G x y v

theorem exists_bypassValue (hxy : x ≠ y) : ∃ r, BypassValue G x y r := by
  by_cases h : G.Reachable x y
  · obtain ⟨r, hr, _⟩ := GraphFlow.resistance_le_dist hxy h
    exact ⟨some r, hr⟩
  · exact ⟨none, h⟩

theorem reading_rule {r : Option ℝ} (hr : BypassValue G x y r)
    (est : ℕ → ℝ) (small : ℕ → Bool) (K : ℕ) {ε : ℝ} (he : ε < 1/24)
    (ha : ∀ j ≤ firstIndex K small,
      GraphFlow.Accurate G x y ((2 : ℝ)^j) ε (est j))
    (hs : ∀ j ≤ firstIndex K small, small j = true ↔ 5/12 < est j) :
    ComparisonRule K small r := by
  intro j hj
  have hp : (0 : ℝ) < 2^j := by positivity
  cases r with
  | none =>
      have h := (abs_le.mp ((ha j hj).2 hr)).2
      cases hb : small j with
      | false => rfl
      | true =>
          have := (hs j hj).mp hb
          exfalso
          linarith
  | some v =>
      have hv : 0 < v := hr.1
      have hd : 0 < (2 : ℝ)^j + v := by positivity
      have hacc := abs_le.mp ((ha j hj).1 v hr)
      constructor
      · intro hb
        have ht := (hs j hj).mp hb
        have hsignal : (1 : ℝ)/3 < (2 : ℝ)^j / ((2 : ℝ)^j + v) := by
          linarith [hacc.2]
        have hc := (lt_div_iff₀ hd).mp hsignal
        linarith
      · intro hb
        have ht : est j ≤ 5/12 := by
          by_contra hn
          have htrue := (hs j hj).mpr (lt_of_not_ge hn)
          simp [hb] at htrue
        have hsignal : (2 : ℝ)^j / ((2 : ℝ)^j + v) < 1/2 := by
          linarith [hacc.1]
        have hc := (div_lt_iff₀ hd).mp hsignal
        linarith

theorem reading_bounds {r : Option ℝ} (hr : BypassValue G x y r)
    (est : ℕ → ℝ) (small : ℕ → Bool) (K : ℕ) {ε : ℝ} (he : ε < 1/24)
    (ha : ∀ j ≤ firstIndex K small,
      GraphFlow.Accurate G x y ((2 : ℝ)^j) ε (est j))
    (hs : ∀ j ≤ firstIndex K small, small j = true ↔ 5/12 < est j) :
    cappedBypass ((2 : ℝ)^K) r / 3 ≤ firstSmall K small ∧
      firstSmall K small ≤ 2 * cappedBypass ((2 : ℝ)^K) r := by
  apply firstSmall_spec K small r
  · intro v hv
    subst r
    exact le_of_lt hr.1
  · exact reading_rule hr est small K he ha hs

end PathPrinting.Electrical
