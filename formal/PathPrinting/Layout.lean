module

public import PathPrinting.Slots

@[expose] public section
noncomputable section

namespace PathPrinting.Layout

open scoped BigOperators

variable {V A E : Type} [Fintype V] [Fintype A] [Fintype E]

def endpoint (G : Flow.Net V E) (p : E × Bool) : V :=
  if p.2 then G.tail p.1 else G.head p.1

def inc (G : Flow.Net V E) (v : V) : ℕ := by
  classical
  exact (Finset.univ.filter (fun p : E × Bool => endpoint G p = v)).card

def pinCount (pin : A → V) (v : V) : ℕ := by
  classical
  exact (Finset.univ.filter (fun a => pin a = v)).card

abbrev Spare (G : Flow.Net V E) (pin : A → V) (c : V → ℕ) (h : ℕ) :=
  Σ v : V, Fin (c v - inc G v) ⊕ Fin (h * c v - pinCount pin v)

def layout (G : Flow.Net V E) (pin : A → V) (c : V → ℕ) (h : ℕ) :
    Slots.Layout V A E (Spare G pin c h) where
  G := G
  pin := pin
  spare := Sigma.fst
  aux d := match d.2 with | .inl _ => false | .inr _ => true

theorem layout_valid (G : Flow.Net V E) (pin : A → V) (c : V → ℕ) (h : ℕ)
    (hc : ∀ v, inc G v ≤ c v) (hp : ∀ v, pinCount pin v ≤ h * c v) :
    (layout G pin c h).Valid (fun v => (c v : ℝ)) (h : ℝ) := by
  classical
  constructor <;> intro v
  · have hcount : (Finset.univ.filter (fun x : E × Bool =>
        (match (Sum.inr (Sum.inl x) : Slots.Idx A E (Spare G pin c h)) with
        | .inl a => pin a
        | .inr (.inl (e, true)) => G.tail e
        | .inr (.inl (e, false)) => G.head e
        | .inr (.inr d) => d.1) = v)).card = inc G v := by
      unfold inc
      apply congrArg Finset.card
      apply Finset.ext
      intro x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases x with ⟨e, b⟩
      cases b <;> rfl
    simp only [Fintype.sum_sum_type, Fintype.sum_sigma]
    simp [layout, Slots.Layout.owner, Slots.Layout.isAux, Nat.cast_sub (hc v)]
    convert congrArg (fun n : ℕ => (n : ℝ) + ((c v : ℝ) - inc G v)) hcount using 1
    · congr 2
      congr 1
      ext ⟨e, b⟩
      cases b <;> simp [Finset.mem_filter]
    · ring
  · simp only [Fintype.sum_sum_type, Fintype.sum_sigma]
    simp [layout, Slots.Layout.owner, Slots.Layout.isAux, Nat.cast_sub (hp v)]
    change (pinCount pin v : ℝ) + ((h : ℝ) * c v - pinCount pin v) = _
    ring

omit [Fintype V] in
theorem pinCount_le_of_injective (pin : A → V) (c : V → ℕ) (h : ℕ)
    (hinj : Function.Injective pin) (hc : ∀ v, 1 ≤ c v) (hh : 1 ≤ h) :
    ∀ v, pinCount pin v ≤ h * c v := by
  classical
  intro v
  have hone : pinCount pin v ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    apply hinj
    have ha' : pin a = v := (Finset.mem_filter.mp ha).2
    have hb' : pin b = v := (Finset.mem_filter.mp hb).2
    exact ha'.trans hb'.symm
  exact hone.trans (Nat.mul_pos hh (hc v))

end PathPrinting.Layout
