module

public import PathPrinting.ShotGauge
public import PathPrinting.ShotThreshold

@[expose] public section
namespace PathPrinting.Electrical.Board

variable {m L : ℕ}

/-- Comparisons use only a bounded index from the same observation
alphabet as the sensor. None represents an empty passing set. -/
abbrev Point (m L : ℕ) := Bool × Datum m L × Triple m
abbrev Windows (m L : ℕ) := Bool → Option (Point m L) × Option (Point m L)
abbrev Switches (m L : ℕ) :=
  Option (Datum m L) × Option (Datum m L) × Bool × Option (Datum m L) × Windows m L

def stopPair (v : Datum m L) : ℚ × ℚ := (1,-qhat v)
def optPair (v : Datum m L) : ℚ × ℚ := (1,qhat v)
def aimPair (v : Datum m L) : ℚ × ℚ := (qhat v,min (qz v) (qhat v-qz v))

def spanFactor (last : Bool) (v : Datum m L) : ℚ := if last then 1 else qhat v

def displacement (i : Point m L) : ℚ :=
  let a := qpos (heightOf i.2.1) i.2.2
  let z := qz i.2.1
  if i.1 then a-z else z-a

def bandPair (last far : Bool) (i : Point m L) : ℚ × ℚ :=
  (spanFactor last i.2.1,if far then -displacement i else displacement i)

noncomputable def widthRate (R : Rules) (B : ℝ) (last : Bool) :=
  if last then R.b*B else turn R.q/128

noncomputable def spanWidth (R : Rules) (B : ℝ) (last : Bool) (v : Datum m L) :=
  if last then R.b*B else turn R.q/128 * (unpack v).hat

/-- Parameters for a whole test, fixed before its first draw. Neither
the graph nor a realized observation enters this choice. -/
noncomputable def switches (m L : ℕ) (R : Rules) (B : ℝ) : Switches m L :=
  (preset stopPair (-(R.D₀*B)),preset optPair (R.a*B),decide (R.B₀ ≤ B),
    preset aimPair (turn R.q),fun last =>
      (preset (bandPair last false) (widthRate R B last),
       preset (bandPair last true) (-2*widthRate R B last)))

def again (k : Switches m L) (v : Datum m L) : Bool := !accepts stopPair k.1 v
def extraJump (k : Switches m L) (v : Datum m L) : Bool :=
  k.2.2.1 && accepts optPair k.2.1 v
def aim (k : Switches m L) (v : Datum m L) : Bool := accepts aimPair k.2.2.2.1 v

def inBand (k : Switches m L) (last : Bool) (v : Datum m L) (right : Bool)
    (x : Triple m) : Bool :=
  let f := k.2.2.2.2 last
  let i := (right,v,x)
  accepts (bandPair last false) f.1 i && accepts (bandPair last true) f.2 i

variable (R : Rules) (B : ℝ) (v : Datum m L)

theorem again_iff :
    again (switches m L R B) v = true ↔ R.D₀*B < (unpack v).hat := by
  simp only [again,switches,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,
    accepts_iff stopPair _ v (by simp [stopPair])]
  simp [stopPair,unpack]

theorem extraJump_iff :
    extraJump (switches m L R B) v = true ↔ R.B₀ ≤ B ∧ R.a*B ≤ (unpack v).hat := by
  simp only [extraJump,switches,Bool.and_eq_true,decide_eq_true_eq,
    accepts_iff optPair _ v (by simp [optPair]),optPair,unpack]
  simp

theorem aim_iff :
    aim (switches m L R B) v = true ↔
      turn R.q*(unpack v).hat ≤ (unpack v).z ∧ (unpack v).z ≤ (1-turn R.q)*(unpack v).hat := by
  rw [aim,switches,accepts_iff _ _ _ (qhat_nonneg v)]
  simp only [aimPair,unpack,Rat.cast_min,Rat.cast_sub,le_min_iff]
  exact and_congr_right fun _ => by rw [sub_mul,one_mul,le_sub_comm]

private theorem pair_ok (last far : Bool) (i : Point m L) : 0 ≤ (bandPair last far i).1 := by
  cases last <;> simp [bandPair,spanFactor,qhat_nonneg]

private theorem width_eq (last : Bool) :
    widthRate R B last * spanFactor last v = spanWidth R B last v := by
  cases last <;> simp [widthRate,spanWidth,spanFactor,unpack]

/-- The two closed intervals are tested by the same comparisons of
signed displacement with one and two widths. No division by a measured
resistance, positivity of the width or accuracy assumption is needed. -/
theorem inBand_iff (last right : Bool) (x : Triple m) :
    inBand (switches m L R B) last v right x = true ↔
      let w := spanWidth R B last v
      let z := (unpack v).z
      let lo := if right then z+w else z-2*w
      lo ≤ reading (heightOf v) x ∧ reading (heightOf v) x ≤ lo+w := by
  simp only [inBand,switches,Bool.and_eq_true]
  rw [accepts_iff _ _ _ (pair_ok _ _ _),accepts_iff _ _ _ (pair_ok _ _ _)]
  simp only [bandPair,↓reduceIte,Bool.false_eq_true,Rat.cast_neg,mul_assoc,
    width_eq,displacement,unpack]
  cases right <;> simp only [Bool.false_eq_true,↓reduceIte,Rat.cast_sub,qpos_eq] <;>
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith only [h₁,h₂]

end PathPrinting.Electrical.Board
