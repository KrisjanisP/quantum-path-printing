module

public import PathPrinting.BraidMap

@[expose] public section
namespace PathPrinting.Hidden.Braid.Setup
open Rail Kind

variable {r q m n : ℕ} (c : Setup r q m)

/-- The track cell attached to a leaf on the given side. -/
def pin (s : Bool) (i : Parity.Row r) : Cell r :=
  if s = true ∧ i = home c.hr then ((false,home c.hr),q) else ((s,i),0)

theorem pin_lt (s : Bool) (i : Parity.Row r) : (c.pin s i).2 < q+1 := by
  unfold pin
  split <;> (dsimp; omega)

theorem pin_spec (s : Bool) (i : Parity.Row r) :
    rail (n := n) i (endAt q s) 0 =
      spot c.x (home c.hr) (c.pin s i).1.1 (c.pin s i).1.2
        ⟨(c.pin s i).2,c.pin_lt s i⟩ := by
  cases s
  · simpa [pin, endAt] using (spot_left (n := n) c.x (home c.hr) i).symm
  · by_cases hi : i = home c.hr
    · have hlast (h : q < q+1) : (⟨q,h⟩ : Fin (q+1)) = Fin.last q :=
        Fin.ext (Fin.val_last q).symm
      simpa [pin, endAt, hi, hlast] using (spot_right (n := n) c.full i)
    · simpa [pin, endAt, hi] using (spot_right (n := n) c.full i)

theorem shift_pin (p : Pick r m) (s : Bool) (i : Parity.Row r) :
    c.shift p (c.pin s i).1 (c.pin s i).2 = c.pin s ((c.heap p.1 s).row i) := by
  have hq : size m c.e - 1 = q := by simp [← c.span]
  obtain ⟨hbw, hwb, hbe, heb⟩ := move_ends c.e p.2
  rw [hq] at hbe heb
  by_cases hi : i = home c.hr
  · subst i
    rw [c.to_target]
    cases s
    · change c.shift p (lane c.hr p.1 beam) 0 = (lane c.hr p.1 west, 0)
      rw [c.shift_lane, hbw]
      rfl
    · simp only [pin, true_and, ite_eq_right (target_ne c.hr p.1 true)]
      change c.shift p (lane c.hr p.1 beam) q = (lane c.hr p.1 east, 0)
      rw [c.shift_lane, hbe]
      rfl
  by_cases hj : i = target p.1 s
  · subst i
    rw [c.to_home]
    cases s
    · change c.shift p (lane c.hr p.1 west) 0 = (lane c.hr p.1 beam, 0)
      rw [c.shift_lane, hwb]
      rfl
    · simp only [pin, true_and, ite_eq_right (target_ne c.hr p.1 true)]
      change c.shift p (lane c.hr p.1 east) 0 = (lane c.hr p.1 beam, q)
      rw [c.shift_lane, heb]
      rfl
  have hk : (c.heap p.1 s).row i ≠ home c.hr := by
    rw [← c.to_home p.1 s]
    exact (c.heap p.1 s).row.injective.ne hj
  simp only [pin, hi, hk, and_false, ite_false]
  rw [c.shift_idle p (s,i) 0 (quiet hi hj)]
  simp [idle, hi]

end PathPrinting.Hidden.Braid.Setup
