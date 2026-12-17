module

public import PathPrinting.TriadLayer
public import PathPrinting.OuterRight

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Triad
open Thin Thin.Grid Outer Inspection

variable {k n b w : ℕ}

theorem gap_fit (b : ℕ) : 4 ≤ gap (bits b) ∧ gap (bits b) ≤ bits b := by
  have hh : 8 ≤ bits b := by unfold bits; omega
  have h : 16*bits b ≤ 2^bits b := (Nat.mul_le_mul_right _ (by decide : 16 ≤ 32)).trans
    ((Nat.le_succ _).trans (grid_time b))
  exact ⟨(Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr
    (by omega : 2^3 < 16*bits b),Nat.clog_le_of_le_pow h⟩

theorem grid_gap (n w b J : ℕ) : 4 ≤ (grid n w J b).g := by
  have hh : 8 ≤ bits b := by unfold bits; omega
  have ht : 4 ≤ Nat.clog 2 (32*(32*bits b)) :=
    (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by omega : 2^3 < 32*(32*bits b))
  exact ht.trans (Nat.le_add_left _ _)

/-- Every tag uses the same polynomial modulus. The edge index has
one bit position for inspection and `steps w` positions for a crossing. -/
def Uses (z : Outer.Menu n w b) (k : ℕ) : Prop :=
  ∃ hr : rank k ≤ 160*bits b, ∀ e : Tag b,
    (z.boundary e).b = pick k n (steps w) (field n w b e).g (bits b) hr ∧
    (z.portal e).mask = pick k n 1 (gap (bits b)) (bits b) hr

theorem menu (hn : n ≤ 2^b) (hw : w+1 ≤ 2^b)
    (hr : 124*bits b ≤ rank k) (hs : rank k ≤ 160*bits b) :
    ∃ z : Outer.Menu n w b, Uses z k := by
  have hf (e : Tag b) : (field n w b e).Fits :=
    grid_fit hw (height_le e) ⟨_,rfl⟩ n
  choose j l hj using fun e => (hf e).pick
  have hg := gap_fit b
  let boundary (e : Tag b) : (field n w b e).Station :=
    ⟨j e,l e,pick k n (steps w) (field n w b e).g (bits b) hs,hf e,hj e,
      layer (grid_input hn) (hf e).d_pos (hf e).wide (grid_gap n w b (height e))
        (grid_width hw _ _) hr hs⟩
  let portal (e : Tag b) : (page w b e).Station n :=
    ⟨pick k n 1 (gap (bits b)) (bits b) hs,
      layer (grid_input hn) le_rfl (by omega) hg.1 hg.2 hr hs⟩
  exact ⟨⟨boundary,portal⟩,hs,fun _ => ⟨rfl,rfl⟩⟩

/-- The paid printer can use these specific seed maps. Pad the public
index once, before the graph. The width h grows by at most three. -/
theorem triad_printer (n : ℕ) [NeZero n] (w : ℕ) (a : ℝ) :
    let t := confidence n a
    let b := padding t
    bits b ≤ 3*bits t ∧ ∃ z : Outer.Menu n (clipRank n w) b, Uses z (exponent t) ∧
      ∀ (G : SimpleGraph (Fin n)) (D : ℕ), 1 ≤ D → D ≤ n →
        ∃ code : Writer n (clipRank n w) b (fun _ => 2*D) G,
          PricedAt b w a G D z code := by
  intro t b
  obtain ⟨hl,hu,hr,hs⟩ := padded t
  obtain ⟨hn,hw⟩ := labels_le n w
  have h := sufficient hn hw ((confidence_le n a).trans hl)
  obtain ⟨z,hz⟩ := menu (k := exponent t) h.rules.pins h.rules.rank hr hs
  refine ⟨hu,z,hz,?_⟩
  intro G D hd hD
  obtain ⟨code,hc⟩ := z.service h (fun _ => 2*D) G
  exact ⟨code,priced_at hc hd hD hl⟩

end PathPrinting.Blocks.Triad
