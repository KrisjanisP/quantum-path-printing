module

public import PathPrinting.ArborRowRun

@[expose] public section
namespace PathPrinting.Bits

/-- Two banks of `d` words of `w` bits, stored in a single array. -/
abbrev Flat (d w : ℕ) := Vector Bool (2 * (d * w))

namespace Flat

variable {d w : ℕ}

private theorem row_bit_lt {j l : ℕ} (h : j < l) (k : Fin w) :
    j * w + k.val < l * w := by
  have hmul := Nat.mul_le_mul_right w (Nat.succ_le_of_lt h)
  rw [Nat.succ_mul] at hmul
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left k.isLt _) hmul

/-- Bank-major, then word-major, then bit index. -/
def pos (b : Bool) (x : Pos d w) : Fin (2 * (d * w)) :=
  ⟨(if b then d * w else 0) + x.1.val * w + x.2.val, by
    have h := row_bit_lt x.1.isLt x.2
    cases b <;> simp [Nat.two_mul] <;> omega⟩

theorem pos_injective :
    Function.Injective (fun a : Bool × Pos d w => pos a.1 a.2) := by
  rintro ⟨b, j, k⟩ ⟨c, l, m⟩ hp
  have h := congrArg Fin.val hp
  change (if b then d * w else 0) + j.val * w + k.val =
    (if c then d * w else 0) + l.val * w + m.val at h
  have hjk := row_bit_lt j.isLt k
  have hlm := row_bit_lt l.isLt m
  have hb : b = c := by
    cases b <;> cases c <;> simp at h ⊢ <;> omega
  subst c
  have he : j.val * w + k.val = l.val * w + m.val := by omega
  have hr : j.val = l.val := by
    rcases lt_trichotomy j.val l.val with hj | hj | hj
    · have hlt := row_bit_lt hj k
      omega
    · exact hj
    · have hlt := row_bit_lt hj m
      omega
  have hrow : j = l := Fin.ext hr
  subst l
  have hbit : k = m := Fin.ext (by omega)
  subst m
  rfl

def view (v : Flat d w) : Duo d w :=
  fun b x => v[(pos b x).val]'((pos b x).isLt)

/-- Read the old vector, compute one bit, and overwrite just the destination. -/
def tick (u : Write d w) (v : Flat d w) : Flat d w :=
  let i := pos (!u.src) u.dst
  v.set i.val (u.c.eval (view v u.src)) i.isLt

theorem tick_view (u : Write d w) (v : Flat d w) :
    view (tick u v) = u.eval (view v) := by
  funext b x
  by_cases h : b = !u.src ∧ x = u.dst
  · obtain ⟨rfl, rfl⟩ := h
    simp [view, tick, Write.eval]
  · have hn : (pos (!u.src) u.dst).val ≠ (pos b x).val := by
      intro he
      have hp := @pos_injective d w (!u.src, u.dst) (b, x) (Fin.ext he)
      exact h ⟨(congrArg Prod.fst hp).symm, (congrArg Prod.snd hp).symm⟩
    rw [Write.eval, ite_eq_right h]
    exact Vector.getElem_set_ne (pos (!u.src) u.dst).isLt (pos b x).isLt hn

end Flat
end PathPrinting.Bits
