module

public import PathPrinting.TypedPrice
public import PathPrinting.TimerInstall

@[expose] public section
namespace PathPrinting.Blueprint
open Electrical Timer.Chip

variable {P : Inventory} {A : Type} {d n w m b t e l : ℕ} {s : Stack}
  {a : Memory n (w+1)} {D : Observer P.price}
  (c : Design n (w+1)) (r : Blueprint P d A)

/-- Run a single scope, retaining its typed requests and counting its timer writes. -/
def window (m : ℕ) (a : Memory n (w+1)) : QueueCode P (Option A × ℕ) :=
  r.wired c m a 0 fun z _ j => QueueCode.stop (z,j)

theorem erase_window :
    (r.window c m a).erase = r.erase.window c m a := by
  simp only [window,Timetable.window,erase_wired,QueueCode.erase]

theorem window_bound (k : DriverKit P D l) (hm : m < 2^w) (hs : Holds a t e b s)
    (ht : t ≤ e) (he : e ≤ m) (hb : b+d ≤ n) :
    ∀ z ∈ (k.eval (r.window c m a)).support,
      z.2 ≤ e-t ∧ z.1.1.2 + (z.1.2.flips + z.1.2.raw + z.1.2.perms) ≤
        rate n (w+1) + (4*rate n (w+1)+Spool.fee l)*(e-t) := by
  intro z hz
  let y := ((z.1.1,z.1.2.turns,z.1.2.units),z.2)
  have hy : y ∈ (D.watch (r.erase.window c m a)).support := by
    rw [← r.erase_window c, ← k.project]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨z,hz,rfl⟩
  obtain ⟨hl,hw⟩ := r.erase.window_bound c D hm hs ht he hb y hy
  have hwithin : (r.erase.window c m a).Within (e-t) := by
    rw [r.erase.window_eq c hm hs ht he hb]
    exact (r.erase.logged_within ht).follow le_rfl (fun _ => trivial)
  have hc : z.1.2.turns + z.1.2.units ≤ e-t :=
    ((D.watch_bound _ hwithin y hy).1).trans hl
  -- The observer bound already pays for one copy of turns plus units.
  have hfee : Spool.fee l - 1 + 1 = Spool.fee l :=
    Nat.sub_add_cancel (by unfold Spool.fee; omega)
  have hsplit (q : ℕ) : Spool.fee l * q = q + (Spool.fee l - 1)*q := by
    conv_lhs => rw [← hfee]
    rw [Nat.add_mul, one_mul, Nat.add_comm]
  refine ⟨hl,?_⟩
  calc
    z.1.1.2 + (z.1.2.flips + z.1.2.raw + z.1.2.perms) ≤
        z.1.1.2 + Spool.fee l * (z.1.2.turns + z.1.2.units) :=
      Nat.add_le_add_left (Spool.Account.meter_cost (k.sound _ z hz)) _
    _ = y.1.1.2 + (y.1.2.1 + y.1.2.2) + (Spool.fee l - 1)*(y.1.2.1 + y.1.2.2) := by
      simp only [hsplit, y, Nat.add_assoc]
    _ ≤ rate n (w+1) + (1+4*rate n (w+1))*(e-t) + (Spool.fee l - 1)*(e-t) :=
      Nat.add_le_add hw (Nat.mul_le_mul_left _ hc)
    _ = rate n (w+1) + (4*rate n (w+1)+Spool.fee l)*(e-t) := by
      rw [Nat.add_assoc, ← Nat.add_mul]
      congr 2
      omega

/-- After a funded push, the typed scope uses the earlier of grant and inherited allowance. -/
theorem child_bound (k : DriverKit P D l) (hm : m < 2^w) (hs : Holds a t e b s)
    (ht : t ≤ e) (he : e ≤ m) (hb : b+1+d ≤ n) (u : ℕ) :
    let v := c.exec .push (immediate w m u) a
    ∀ z ∈ (k.eval (r.window c m v)).support,
      z.2 ≤ min u (e-t) ∧ z.1.1.2 + (z.1.2.flips + z.1.2.raw + z.1.2.perms) ≤
        rate n (w+1) + (4*rate n (w+1)+Spool.fee l)*min u (e-t) := by
  simpa only [Nat.add_sub_cancel_left] using
    r.window_bound c k hm (hs.push c ht he hm u) (by omega) (by omega) hb

end PathPrinting.Blueprint
