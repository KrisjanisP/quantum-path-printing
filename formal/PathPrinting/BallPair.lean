module

public import PathPrinting.InitialProbe
public import PathPrinting.BallSchedule

@[expose] public section
noncomputable section
namespace PathPrinting.Balls
open SimpleGraph GraphFlow Forest
open scoped GraphFlow

variable {V : Type} [Fintype V] {G D : SimpleGraph V} {c : V → ℕ}

def weight (c : V → ℕ) (v : V) := (c v : ℝ)

structure Capacity (G : SimpleGraph V) (c : V → ℕ) : Prop where
  pins : ∀ v, 2 ≤ c v
  slots : ∀ v, ports G v ≤ c v

omit [Fintype V] in
theorem weight_nonneg (c : V → ℕ) (v : V) : 0 ≤ weight c v := Nat.cast_nonneg _

theorem Capacity.one (h : Capacity G c) (v : V) : 1 ≤ weight c v := by
  unfold weight
  exact_mod_cast (show 1 ≤ c v from le_trans (by decide) (h.pins v))

/-- Fill disabled slots and insert the two pins. The same capacities are
used for every deletion. Even coincident pins fit at unit scale. -/
abbrev pair (D : SimpleGraph V) (c : V → ℕ) (x y : V) (H : ℕ) :=
  terminalLayout D x y c H

theorem Capacity.valid (h : Capacity G c) (hD : D ≤ G) (x y : V) {H : ℕ} (hH : 1 ≤ H) :
    (pair D c x y H).Valid (weight c) (H:ℝ) := by
  classical
  apply Layout.layout_valid
  · intro v
    exact (inc_le_ports hD _ (Search.net_ok D) v).trans (h.slots v)
  · intro v
    have hp : Layout.pinCount (fun u : Bool => if u then x else y) v ≤ 2 := by
      exact (Finset.card_filter_le _ _).trans (by simp)
    exact hp.trans ((h.pins v).trans (Nat.le_mul_of_pos_left _ hH))

omit [Fintype V] in
theorem end_mem (G : SimpleGraph V) (e : G.edgeSet) : (Search.net G).tail e ∈ e.val := by
  rw [← Search.net_ok G e,Sym2.mem_iff]
  exact Or.inl rfl

end PathPrinting.Balls
