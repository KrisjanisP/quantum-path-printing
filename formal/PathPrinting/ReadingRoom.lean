module

public import PathPrinting.ClockReading
public import PathPrinting.ClockWindow

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

open SimpleGraph Terminal Schedule
variable {V X : Type} [Fintype V] {G F : SimpleGraph V} {s t : V}
  {p : G.Walk s t} {a w : ℕ} {c : V → ℕ} {T : Option ℕ} {μ : PMF X}

theorem Site.room {u : ℕ} {A : Search F}
    (l : Site (scheme p u (a+5)) c A) (ht : u ≤ 8*Fintype.card V)
    (ha : a+22 ≤ Nat.clog 2 (Fintype.card V)) :
    A.b ≤ 20 * Nat.clog 2 (Fintype.card V) ∧
      A.K ≤ 30 * Nat.clog 2 (Fintype.card V) := by
  have hw := scheme_window p u (a+2) ht (by omega)
  have hb : A.b ≤ 20 * Nat.clog 2 (Fintype.card V) := by
    rw [l.height]
    simpa [Nat.add_assoc,Site.level] using hw.2.2.2.2.2.2.2 l.level
  have hk := componentIndex_le (Fintype.card V) A.b (∑ v, c v)
  rw [← l.last] at hk
  constructor
  · exact hb
  · omega

theorem terminal_room (p : G.Walk s t) (ha : a+22 ≤ Nat.clog 2 (Fintype.card V))
    (j : Index (terminalIndex (Fintype.card V))) :
    tick j.1 ≤ 2^(31 * Nat.clog 2 (Fintype.card V)) := by
  have hw := scheme_window p 0 (a+2) (by omega) (by omega)
  have hj := j.1.isLt
  have hc : terminalIndex (Fintype.card V) ≤ 4 * Nat.clog 2 (Fintype.card V) :=
    hw.2.2.2.2.2.2.1
  unfold tick
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem ClockReading.clock_bits (z : ClockReading p (a+5) c T X μ w)
    (ht : T.getD 0 ≤ 8*Fintype.card V)
    (ha : a+22 ≤ Nat.clog 2 (Fintype.card V)) :
    z.clock ≤ 2^(31 * Nat.clog 2 (Fintype.card V)) := by
  have component {u : ℕ} {F : SimpleGraph V} {A : Search F}
      (l : Site (scheme p u (a+5)) c A)
      (hu : u ≤ 8*Fintype.card V) :
      A.ClocksWithin ((2^(31 * Nat.clog 2 (Fintype.card V)) : ℕ) : ℝ) := by
    have hk := (l.room hu ha).2
    have hn : longClock A.K ≤ 2^(31 * Nat.clog 2 (Fintype.card V)) := by
      calc
        longClock A.K = 2^(10+A.K+1) := by simp [longClock, tick, pow_add, Nat.mul_assoc]
        _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
    apply A.clocksWithin
    exact_mod_cast hn
  cases z with
  | scale i j => exact terminal_room p ha j
  | root u σ j _ => exact terminal_room p ha j
  | test l i =>
    have h := (component l ht).1 i
    exact_mod_cast h
  | label l q i _ =>
    have h := (component l ht).2.1 _ i
    exact_mod_cast h
  | edge l i =>
    have h := (component l ht).2.2 i
    exact_mod_cast h

end PathPrinting.Forest
