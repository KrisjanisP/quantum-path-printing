module

public import PathPrinting.TimerRunner
public import PathPrinting.TimerWatch

@[expose] public section
namespace PathPrinting.Timetable
open Timer.Chip

variable {P : Pricing} {A : Type} {d n w m b t e : ℕ} {s : Stack} {a : Memory n (w+1)}
  (c : Design n (w+1)) (r : Timetable P d A)

/-- Measure the subexecution up to the boundary of this scope. Entry
and return are charged in its caller. No extra boot or guard is run. -/
def window (m : ℕ) (a : Memory n (w+1)) :=
  r.wired c m a 0 fun z _ j => Recipe.stop (z,j)

theorem window_eq (hm : m < 2^w) (hs : Holds a t e b s) (ht : t ≤ e) (he : e ≤ m)
    (hb : b+d ≤ n) :
    r.window c m a = (r.logged t e).follow fun z => Recipe.stop (z.1,rate n (w+1)*z.2.2) := by
  rw [window,logged,eval_follow]
  simpa only [Nat.mul_zero,Nat.zero_add,Recipe.follow] using
    r.wired_eq c hm hs ht he hb 0 0 (fun z _ j => Recipe.stop (z,j))
      (fun z _ j => Recipe.stop (z,rate n (w+1)*j)) (by intros; simp)

/-- A local deadline also bounds all nested timer writes and the
two sensor counts, even when the scope times out. These are counts
of the same execution. No extra deadline test uses the observed cost. -/
theorem window_bound (D : Observer P) (hm : m < 2^w) (hs : Holds a t e b s)
    (ht : t ≤ e) (he : e ≤ m) (hb : b+d ≤ n) :
    ∀ z ∈ (D.watch (r.window c m a)).support,
      z.2 ≤ e-t ∧ z.1.1.2 + (z.1.2.1 + z.1.2.2) ≤
        rate n (w+1) + (1+4*rate n (w+1))*(e-t) := by
  rw [window_eq c r hm hs ht he hb,D.watch_send]
  intro z hz
  obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
  obtain ⟨hc,hl⟩ := D.watch_bound _ (r.logged_within ht) _ hy
  have hr : (y.1.1,y.2) ∈ (r.logged t e).law.support := by
    rw [← D.watch_law]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨_,hy,rfl⟩
  have hx : y.1.1.2.2 ≤ 4*(e-t)+1 := by
    have := (r.logged_bound t e ht _ hr).2.2
    dsimp only at this
    split at this <;> omega
  refine ⟨hl,?_⟩
  exact (Nat.add_le_add (Nat.mul_le_mul_left _ hx) (hc.trans hl)).trans (by ring_nf; exact le_rfl)

/-- After a funded entry, even an arbitrarily large local grant uses
at most the earlier of grant and inherited allowance. -/
theorem child_bound (D : Observer P) (hm : m < 2^w) (hs : Holds a t e b s)
    (ht : t ≤ e) (he : e ≤ m) (hb : b+1+d ≤ n) (k : ℕ) :
    let v := c.exec .push (immediate w m k) a
    ∀ z ∈ (D.watch (r.window c m v)).support,
      z.2 ≤ min k (e-t) ∧ z.1.1.2 + (z.1.2.1 + z.1.2.2) ≤
        rate n (w+1) + (1+4*rate n (w+1))*min k (e-t) := by
  simpa only [Nat.add_sub_cancel_left] using
    r.window_bound c D hm (hs.push c ht he hm k) (by omega) (by omega) hb

end PathPrinting.Timetable
