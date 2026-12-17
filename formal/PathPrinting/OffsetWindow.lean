module

public import PathPrinting.OffsetTrace
public import PathPrinting.TypedWindow

@[expose] public section
namespace PathPrinting.Electrical.Beam.Bench
open Physical Timer.Chip

variable {V A X : Type} [Fintype V] {G : SimpleGraph V} {u p r l : ℕ}
  {P : Ports G p} {B : Adapter V A p r l} {O : A → Word r} (b : Bench P B O u)
  {v : Bounds} {d n w m i t e : ℕ} {s : Stack} {a : Memory n (w+1)}
  (c : Design n (w+1)) (f : Blueprint (Menu P v) d X)

/-- Local version of the combined bill. Apart from the one possible
failed guard, the whole charge scales with the inherited allowance. -/
theorem scope (hn : 1 ≤ v.N) (hm : m < 2^w) (hs : Timer.Chip.Holds a t e i s)
    (ht : t ≤ e) (he : e ≤ m) (hi : i+d ≤ n) :
    ∀ z ∈ ((b.kit v).record (settingOf P) (f.window c m a)).support,
      z.2 ≤ e-t ∧ Audited v u p r l z.1 z.2 ∧
      z.1.1.1.2 + (z.1.1.2.flips + z.1.1.2.raw + z.1.1.2.perms) +
        (z.1.2.map (localCost u)).sum ≤
        rate n (w+1) + (4*rate n (w+1)+Spool.fee l+extra v u)*(e-t) := by
  intro z hz
  have hr : (z.1.1,z.2) ∈ ((b.kit v).eval (f.window c m a)).support := by
    rw [← (b.kit v).record_eval (settingOf P)]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨z,hz,rfl⟩
  obtain ⟨hc,hb⟩ := f.window_bound c (b.kit v) hm hs ht he hi _ hr
  have ha := b.queue_bound hn _ z hz
  refine ⟨hc,ha,?_⟩
  rw [Nat.add_mul _ (extra v u),← Nat.add_assoc (rate n (w+1))]
  exact Nat.add_le_add hb (ha.2.2.2.trans (Nat.mul_le_mul_left _ hc))

theorem child (hn : 1 ≤ v.N) (hm : m < 2^w) (hs : Timer.Chip.Holds a t e i s)
    (ht : t ≤ e) (he : e ≤ m) (hi : i+1+d ≤ n) (grant : ℕ) :
    let mem := c.exec .push (immediate w m grant) a
    let cap := min grant (e-t)
    ∀ z ∈ ((b.kit v).record (settingOf P) (f.window c m mem)).support,
      z.2 ≤ cap ∧ Audited v u p r l z.1 z.2 ∧
      z.1.1.1.2 + (z.1.1.2.flips + z.1.1.2.raw + z.1.1.2.perms) +
        (z.1.2.map (localCost u)).sum ≤
        rate n (w+1) + (4*rate n (w+1)+Spool.fee l+extra v u)*cap := by
  simpa only [Nat.add_sub_cancel_left] using
    b.scope c f hn hm (hs.push c ht he hm grant) (by omega) (by omega) hi

end PathPrinting.Electrical.Beam.Bench
