module

public import PathPrinting.TriadPorts

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Triad
open Thin Thin.Grid Outer Inspection

variable {k n b w J : ℕ}

/-- Prefixes of either the first or the concatenated tape. The key
fields use the widths of the existing crossing plan, not the padded h. -/
def Crossing (k : ℕ) (s : (grid n w J b).Station) : Prop :=
  let c := grid n w J b
  let p := c.plan s.j s.l
  tape s ≤ 1038336*(w+1)*bits b^2 ∧
    Wired k (bits b) (steps w) s.b ∧
    Capable k (bits b) (steps w) w p.m p.d s.j s.b ∧
    Capable k (bits b) (steps w) w p.m p.d (s.j+s.l) s.b

/-- The inspection order, including replay, has no w factor in the
seed length or the cost of one comparison. -/
def Replay (k : ℕ) (s : (Sheet.publicSheet w J b).Station n) : Prop :=
  let c := Sheet.publicSheet w J b
  c.tape n ≤ 348*bits b^2 ∧ Wired k (bits b) 1 s.mask ∧
    Capable k (bits b) 1 0 (bits b) (bits b) c.l s.mask

theorem crossing_wired (hn : n ≤ 2^b) (hw : w+1 ≤ 2^b)
    (s : (grid n w J b).Station) (hr : rank k ≤ 160*bits b)
    (he : s.b = pick k n (steps w) (grid n w J b).g (bits b) hr) : Crossing k s := by
  have hh : 1 ≤ bits b := by unfold bits; omega
  have hd : steps w ≤ bits b :=
    (Nat.le_succ _).trans (s.sized.wide.trans (grid_width hw n J))
  have ht := grid_layers s
  have ht' : s.j ≤ 3072*(w+1)*bits b := (Nat.le_add_right _ _).trans ht
  have ha : Nat.clog 2 n ≤ bits b := Nat.clog_le_of_le_pow (grid_input hn)
  have hl : s.j+s.l < 2^bits b := by
    have := grid_size hw n J
    have := s.chosen.first
    have := s.chosen.more
    have := Nat.two_pow_pos (bits b)
    omega
  have ho : s.j < 2^bits b := (Nat.le_add_right _ _).trans_lt hl
  refine ⟨grid_tape hw hn s,?_⟩
  rw [he]
  exact ⟨wired _ _ hh hr hd,
    capable hr hh hd s.chosen.sized.old_fits ho ha s.chosen.sized.label ht',
    capable hr hh hd s.chosen.sized.fits hl ha s.chosen.sized.label ht⟩

theorem replay_wired (s : (Sheet.publicSheet w J b).Station n)
    (hf : (Sheet.publicSheet w J b).Fits n) (hr : rank k ≤ 160*bits b)
    (he : s.mask = pick k n 1 (gap (bits b)) (bits b) hr) : Replay k s := by
  have hh : 1 ≤ bits b := by unfold bits; omega
  have hl := hf.depth.trans_lt Nat.lt_two_pow_self
  refine ⟨hf.cap,?_⟩
  rw [he]
  exact ⟨wired _ _ hh hr hh,capable hr hh hh hl hl le_rfl hf.pins
    (hf.depth.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 3072*(0+1))))⟩

def Equipped (z : Outer.Menu n w b) (k : ℕ) : Prop :=
  Uses z k ∧ ∀ e : Tag b, Crossing k (z.boundary e) ∧ Replay k (z.portal e)

theorem Uses.equipped {z : Outer.Menu n w b} (hz : Uses z k)
    (hn : n ≤ 2^b) (hw : w+1 ≤ 2^b) : Equipped z k := by
  refine ⟨hz,?_⟩
  obtain ⟨hr,he⟩ := hz
  exact fun e => ⟨crossing_wired hn hw _ hr (he e).1,
    replay_wired _ (Sheet.fit hn hw (height_le e) ⟨_,rfl⟩) hr (he e).2⟩

/-- One public menu supports the timed Shot writer and clean prefix
comparisons on both families of tapes. The two prices are separate. -/
theorem equipped_printer (n : ℕ) [NeZero n] (w : ℕ) (a : ℝ) :
    let t := confidence n a
    let b := padding t
    bits b ≤ 3*bits t ∧ ∃ z : Outer.Menu n (clipRank n w) b, Equipped z (exponent t) ∧
      ∀ (G : SimpleGraph (Fin n)) (D : ℕ), 1 ≤ D → D ≤ n →
        ∃ code : Writer n (clipRank n w) b (fun _ => 2*D) G,
          PricedAt b w a G D z code := by
  intro t b
  obtain ⟨hu,z,hz,hp⟩ := triad_printer n w a
  obtain ⟨hn,hw⟩ := labels_le n w
  have h := sufficient hn hw ((confidence_le n a).trans (padded t).1)
  exact ⟨hu,z,hz.equipped h.rules.pins h.rules.rank,hp⟩

end PathPrinting.Blocks.Triad
