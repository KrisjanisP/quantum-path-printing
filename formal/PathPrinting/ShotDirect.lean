module

public import PathPrinting.ShotKeys
public import PathPrinting.ShotConstants
public import PathPrinting.ShotCutsRat

@[expose] public section
namespace PathPrinting.Electrical.Board.Tuning

def rateFor (t : Tuning) (j : ℕ) (last : Bool) : ℚ :=
  if last then t.width * 2^j else t.angle/128

/-- Generate the predicates for a bypass exponent as it arrives.
The installed version needs no search over possible measurement tuples. -/
def direct (t : Tuning) (m L j : ℕ) : Gates m L where
  more v := !acceptsRat stopPair (-(t.start*2^j)) v
  final v := decide (t.base ≤ 2^j) && acceptsRat optPair (t.small*2^j) v
  steer v := acceptsRat aimPair t.angle v
  band last v right x :=
    let i := (right,v,x)
    let r := t.rateFor j last
    acceptsRat (bandPair last false) r i && acceptsRat (bandPair last true) (-2*r) i

def keys (t : Tuning) : Keys where
  row m L i := t.direct m L i.val
  screen m := balanceRat m t.balance
  amplify m := rejectRat m t.reject
  keep b := keepRat b t.q

private theorem compare {ι : Type} [Fintype ι] (f : ι → ℚ × ℚ) (i : ι)
    {q : ℚ} {c : ℝ} (hc : (q : ℝ) = c) (hi : 0 ≤ (f i).1) :
    acceptsRat f q i = accepts f (preset f c) i := by
  rw [← hc,accepts_eq_acceptsRat f q i hi]

variable {t : Tuning} {R : Rules} (h : t.Models R)
include h

theorem Models.rateFor (j : ℕ) (last : Bool) :
    (t.rateFor j last : ℝ) = widthRate R (2^j) last := by
  cases last <;> simp [Tuning.rateFor,widthRate,h.angle,h.width]

theorem Models.direct (m L j : ℕ) :
    t.direct m L j = gates (switches m L R (2^j)) := by
  apply Gates.ext
  · funext v
    exact congrArg Bool.not (compare stopPair v (q := -(t.start*2^j)) (c := -(R.D₀*2^j))
      (by simp [h.start]) (by simp [stopPair]))
  · funext v
    have hb : decide (t.base ≤ 2^j) = decide (R.B₀ ≤ (2:ℝ)^j) := by
      apply decide_eq_decide.mpr
      rw [← Rat.cast_le (K := ℝ)]
      simp [h.base]
    simp only [Tuning.direct,gates,extraJump,switches,hb]
    rw [compare optPair v (q := t.small*2^j) (c := R.a*2^j)
      (by simp [h.small]) (by simp [optPair])]
  · funext v
    exact compare aimPair v h.angle (qhat_nonneg v)
  · funext last v right x
    have hs (far : Bool) : 0 ≤ (bandPair last far (right,v,x)).1 := by
      cases last <;> simp [bandPair,spanFactor,qhat_nonneg]
    have hf : ((-2*t.rateFor j last : ℚ) : ℝ) = -2 * widthRate R (2^j) last := by
      simp [h.rateFor]
    exact congrArg₂ Bool.and (compare _ _ (h.rateFor j last) (hs false))
      (compare _ _ hf (hs true))

theorem Models.keys : t.keys = presets R := by
  apply Keys.ext
  · exact funext fun m => funext fun L => funext fun i => h.direct m L i.val
  · funext m
    simp only [Tuning.keys,presets,balanceRat_eq,h.balance]
  · funext m
    simp only [Tuning.keys,presets,rejectRat_eq,h.reject]
  · funext b
    simp only [Tuning.keys,presets,keepRat_eq,h.quota]

def Models.control : Control R := ⟨t.keys,h.keys⟩

end PathPrinting.Electrical.Board.Tuning
