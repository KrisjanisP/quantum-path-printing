module

public import PathPrinting.TimerState

@[expose] public section
namespace PathPrinting.Timer.Chip
open Bits

variable {d w t e m b : ℕ} {a : Memory d (w+1)} {r : Stack}
  (c : Design d (w+1))

/-- In the failure case `room` must be read from the subtraction
performed before setting `now` to the deadline. -/
theorem Holds.spend (h : Holds a t e b r) (ht : t ≤ e) (he : e ≤ m) (hm : m < 2^w) (k : ℕ) :
    let a' := c.exec .spend (immediate w m k) a
    answer a' = decide (t+k ≤ e) ∧ residual a' = e-t ∧ Holds a' (min (t+k) e) e b r := by
  obtain ⟨s,hs,hn,hl,hr⟩ := h
  obtain ⟨hf,hu,hd⟩ := clipped hm s hn hl ht he k
  have ho := c.exec_eq .spend (immediate w m k) s a hs
  exact ⟨(answer_eq (by omega) _ _ ho).trans hf,(residual_eq _ _ ho).trans hd,_,ho,hu,hl,hr⟩

theorem Holds.push (h : Holds a t e b r) (ht : t ≤ e) (he : e ≤ m) (hm : m < 2^w)
    (k : ℕ) :
    Holds (c.exec .push (immediate w m k) a) t (t+min k (e-t)) (b+1)
      (cons e (decide (k ≤ e-t)) r) := by
  obtain ⟨s,hs,hn,hl,hr⟩ := h
  obtain ⟨hf,hu,_⟩ := clipped hm s hn hl ht he k
  have ho := c.exec_eq .push (immediate w m k) s a hs
  refine ⟨_,ho,hn,hu.trans (by omega),?_⟩
  rintro ⟨_|j,hj⟩ hlt
  · simp only [step,File.down,ite_true,cons,hl,hf]
    simp only [show t+k ≤ e ↔ k ≤ e-t by omega]
  · exact hr ⟨j,by omega⟩ (Nat.lt_of_succ_lt_succ hlt)

/-- The restored time comes from the child. Both the parent's limit
and its permission to resume after a failed child come from the stack. -/
theorem Holds.pop {u : Bool} {v : ℕ} (h : Holds a t v (b+1) (cons e u r)) (hb : b < d) :
    let a' := c.exec .pop 0 a
    answer a' = u ∧ Holds a' t e b r := by
  obtain ⟨s,hs,hn,_,hr⟩ := h
  have ho := c.exec_eq .pop 0 s a hs
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj (hr 0 (Nat.zero_lt_succ _))
  refine ⟨(answer_eq (by omega) _ _ ho).trans h₂,_,ho,hn,h₁,?_⟩
  intro j hj
  simp only [step,File.up,dite_eq_left (show j.val+1 < d+1 by omega)]
  exact hr ⟨j.val+1,by omega⟩ (Nat.succ_lt_succ hj)

end PathPrinting.Timer.Chip
