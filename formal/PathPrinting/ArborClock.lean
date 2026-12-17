module

public import PathPrinting.ArborBound
public import PathPrinting.ReadoutHeight

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor

variable {V : Type} [Fintype V] {a : ℕ} (b : Setup V) (c : V → ℕ) (u : Site V (a+2))

theorem site_room (ht : SizeOK V u.T) (ha : a+22 ≤ Nat.clog 2 (Fintype.card V)) :
    let l := Nat.clog 2 (Fintype.card V)
    16*(base b c u).H ≤ 2^(21*l) ∧
      (∀ i : Schedule.Index (base b c u).K, ComponentTest.atClock i ≤ 2^(31*l)) ∧
      ∀ i : (base b c u).Clock, longClock i ≤ 2^(31*l) := by
  intro l
  have hl : a+22 ≤ l := ha
  have hw := scheme_window (.nil : (⊥ : SimpleGraph V).Walk b.s b.s) u.T (a+2) ht.1
    (by omega)
  have hb : (base b c u).b ≤ 20*l :=
    hw.2.2.2.2.2.2.2 (min u.i (shape b.s u.T (a+2)).m)
  have hk : (base b c u).K ≤ 5+(base b c u).b+l :=
    componentIndex_le (Fintype.card V) (base b c u).b (∑ v, c v)
  have hlong (i : (base b c u).Clock) : longClock i ≤ 2^(31*l) := by
    have hi := i.isLt
    calc
      longClock i = 2^(10+((i : ℕ)+1)) := by
        change 2^10 * 2^((i : ℕ)+1) = _
        rw [← pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨?_, ?_, hlong⟩
  · change 2^4 * 2^(base b c u).b ≤ _
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · intro i
    have hi : ComponentTest.atClock i ≤ longClock i.1 := by
      unfold ComponentTest.atClock longClock
      split <;> omega
    exact hi.trans (hlong i.1)

theorem site_clocks (M : ℕ) (hu : 0 < ∑ v, c v) (hm : ∑ v, c v ≤ M) :
    let Q := shape b.s u.T (a+2)
    (base b c u).ClocksWithin (componentLimit (Q.H (min u.i Q.m)) M) := by
  exact CutPlan.Meter.device_clocks (p := (.nil : (⊥ : SimpleGraph V).Walk b.s b.s))
    (T := u.T) (a := a+5) (gauge b c u.T u.z) u.i ⊤ u.x (fun _ => false) hu hm

end PathPrinting.Forest.Arbor
