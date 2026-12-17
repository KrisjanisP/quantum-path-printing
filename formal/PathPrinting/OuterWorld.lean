module

public import PathPrinting.PortalPublic

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Outer
open SimpleGraph Portal Locality Electrical Balls

variable {V : Type} [Fintype V] {G : SimpleGraph V} {s t : V} {p : G.Walk s t}
    {P : Settings} {d : V → ℕ} {D : ℝ} {w : ℕ}

theorem resists (hw : Bounded (core G s t) w) (hp : p.length = G.dist s t) :
    Resists p (1/((w:ℝ)+1)) := by
  intro a b q hq hpos
  have hl := length_eq_dist_of_subwalk hp hq
  have hab := (dist_ne_zero_iff_ne_and_reachable.mp (hl ▸ hpos.ne')).1
  have hpath := p.isPath_of_length_eq_dist hp
  have ha : OnRoute G s t a := ⟨p,hpath,hq.support_subset q.start_mem_support⟩
  have hb : OnRoute G s t b := ⟨p,hpath,hq.support_subset q.end_mem_support⟩
  obtain ⟨r,hr,_,hbound⟩ := hw.distance le_rfl ha hb hab q.reachable
  refine ⟨r,hr,?_⟩
  rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity),hl,mul_comm r]
  exact hbound

theorem world (hw : Bounded (core G s t) w) (hp : p.length = G.dist s t)
    (hP : Precision P) (hd : Capacity G d) (hD : 1 ≤ D) (hf : 5*P.θ < 1/24)
    (hc : 4*D/P.θ * (p.length*OnePin.mass (Slots.cut G s (weight d))) ≤
      (Calibration.clock P.clocks)^2) :
    ∃ f, World p P d D (P.θ/16) (1/((w:ℝ)+1)) f := by
  have hγ : 1/((w:ℝ)+1) ≤ 1 :=
    (div_le_iff₀ (by positivity)).2 (by simp)
  have hσ : 0 < P.θ/16 := div_pos hP.pos (by norm_num)
  obtain ⟨f,hf'⟩ := path_profiles p (p.isPath_of_length_eq_dist hp)
    (resists hw hp) (by positivity) hγ hD hσ (by linarith [hP.small])
  exact ⟨f,hp,hf',hP,hd,hD,hσ,by linarith,hf,hc⟩

end PathPrinting.Blocks.Outer
