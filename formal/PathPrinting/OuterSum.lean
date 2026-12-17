module

public import PathPrinting.OuterJudge
public import PathPrinting.OuterBound
public import PathPrinting.OuterRead
public import PathPrinting.OuterCover
public import PathPrinting.OuterMask
public import PathPrinting.OuterPrice

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Outer
open Kruskal Electrical SimpleGraph Locality Balls Paid Inspection Portal Thin.Grid

variable {n w b k : ℕ}

theorem lamps_le (n w b : ℕ) : FitsPow (base w b) (lamps n w b) 34 := by
  have hx := (base_bounds w b).1
  exact ((FitsPow.one (by omega : 512 ≤ base w b)).mul (rays n w b).1).pad
    (by omega) (by decide)

theorem public_rules (hn : n ≤ 2^k) (hw : w+1 ≤ 2^k) (hb : 5*(k+1) ≤ b) :
    Rules n w b (lamps n w b) (rangeCap w b) (equipment n w b) := by
  obtain ⟨_,_,hv,he,hl,_⟩ := settings_ok n w b (1024*bits b)
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k ≤ b)
  refine ⟨hn.trans hp,hw.trans hp,scale_room hn hw hb,?_,?_,?_,hv,he,hl⟩
  all_goals
    obtain ⟨hx,hw',_⟩ := base_bounds w b
    have h₂ : 2 ≤ base w b := by omega
    unfold rangeCap
  · exact_mod_cast (show 4 ≤ base w b^132 from
      (FitsPow.one (by omega : 4 ≤ base w b)).pad h₂ (by decide))
  · have hm := (FitsPow.one (by omega : 32 ≤ base w b)).mul (FitsPow.one hw')
    exact_mod_cast (show reach n w b*(32*(w+1)) ≤ base w b^132 from
      ((rays n w b).2.mul hm).pad h₂ (by decide))
  · have hs := (cover_le (lamps_le n w b)).2.2.1
    exact_mod_cast (show Portal.spread w (bits b) ≤ base w b^132 from hs.pad h₂ (by decide))

theorem coefficient_le (hn : n ≤ 2^b) (hw : w+1 ≤ 2^b) :
    coefficient n w b (lamps n w b) (rangeCap w b) (equipment n w b) ≤ (base w b:ℝ)^1024 := by
  obtain ⟨hx,hw',hh⟩ := base_bounds w b
  have hd := (rays n w b).1
  have hi : RatePow (base w b) (1/(equipment n w b).θ) 32 := by
    rw [equipment,settings_theta,one_div_one_div]
    exact hd.cast
  have hD : RatePow (base w b) (rangeCap w b) 132 := ⟨by unfold rangeCap; positivity,le_rfl⟩
  have hc := calls_le hn hw
  have he : (grid n w 1 b).calls ≤ 2^(240*bits b) := by
    rw [show 240*bits b = 3*bits b*80 by omega]
    exact hc.binary hw
  obtain ⟨hp,hs⟩ := readings hd (samples_le hn hw) he
  obtain ⟨hspan,hlen,_,hm⟩ := cover_le (lamps_le n w b)
  have ht := tariff_le hx hh hspan hlen hm hi hp hs
  have hu := unit_le hx hD hi hp hs
  exact budget_le hx hw' hh (cost_le hx hw' hh hD hu hc ht) (locality_le hx hw' hh hn hD hi)

theorem sufficient (hn : n ≤ 2^k) (hw : w+1 ≤ 2^k) (hb : 5*(k+1) ≤ b) :
    Sufficient n w b := by
  have hr := public_rules hn hw hb
  exact ⟨⟨k,hn,hw,hb⟩,hr,coefficient_le hr.pins hr.rank⟩

end PathPrinting.Blocks.Outer
