module

public import PathPrinting.BranchBank

@[expose] public section
noncomputable section
namespace PathPrinting.Deferred.Press
variable {I A H B C V : Type} [Fintype I] [Fintype B]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (p : Press I A H B C V)

abbrev Frame (I H C V : Type) := (Option C × List V) × Bank I H

def start : PMF B :=
  PMF.ofFintype (fun b => ENNReal.ofReal (‖p.prepare b‖^2)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),p.normalized,ENNReal.ofReal_one])

/-- One actual round: stay stopped, or issue one controlled query,
sample the instrument and retain only the normalized selective state. -/
def tick (o : I → A) (z : Frame I H C V) : PMF (Frame I H C V) :=
  match z.1.1 with
  | none => PMF.pure z
  | some s =>
    let u := p.fetch o (some s) z.2
    (p.measure (some s) u).map fun b => (p.advance z.1 b,unit (p.split s b u))

def run (o : I → A) : ℕ → PMF (Frame I H C V)
  | 0 => p.start.map fun b => (p.beginAt b,unit (p.prepare b))
  | t+1 => (run o t).bind (p.tick o)

theorem tick_stop (o : I → A) (w : List V) (v : Bank I H) :
    p.tick o ((none,w),v) = PMF.pure ((none,w),v) := rfl

theorem pad_kernel (o : I → A) (v : Bank I H) : p.kernel o none v = PMF.pure p.pad := by
  classical
  by_cases hv : v = 0
  · subst v
    simp [kernel,measure,p.fetch_norm,unit]
  apply PMF.ext
  intro b
  rw [p.kernel_apply _ _ _ hv,PMF.pure_apply]
  change ENNReal.ofReal (‖p.operator none b (unit v)‖^2) = _
  by_cases hb : b = p.pad
  · simp [hb,operator,unit_norm _ hv]
  · simp [hb,operator]

theorem collapse (o : I → A) (s : Option C) (b : B) (v : Bank I H) :
    unit (p.operator s b (p.fetch o s (unit v))) = unit (p.operator s b (p.fetch o s v)) := by
  by_cases hv : v = 0
  · subst v
    simp [unit]
  rw [p.fetch_unit,map_smul]
  generalize p.operator s b (p.fetch o s v) = y
  rw [unit,unit,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg v),Complex.ofReal_mul,Complex.ofReal_inv,smul_smul]
  congr 1
  rw [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel₀ (by exact_mod_cast norm_ne_zero_iff.mpr hv),
    mul_one]

theorem tick_unit (o : I → A) (z : Option C × List V) (v : Bank I H) :
    p.tick o (z,unit v) = (p.kernel o z.1 v).map fun b =>
      (p.advance z b,unit (p.operator z.1 b (p.fetch o z.1 v))) := by
  rcases z with ⟨_|s,w⟩
  · simp only [p.tick_stop,p.pad_kernel,PMF.pure_map]
    rw [(p.stopped o w v).1,(p.stopped o w v).2.2.1]
    rfl
  · change (p.kernel o (some s) v).map (fun b =>
      (p.advance (some s,w) b,unit (p.operator (some s) b (p.fetch o (some s) (unit v))))) = _
    simp only [p.collapse]

end PathPrinting.Deferred.Press
