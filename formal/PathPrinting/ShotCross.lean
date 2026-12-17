module

public import PathPrinting.ShotRanges
public import PathPrinting.ShotWord

@[expose] public section
namespace PathPrinting.Electrical.Board

theorem RatRoom.cross {a b c : ℚ} {u v w : ℕ}
    (hc : RatRoom c u) (ha : RatRoom a v) (hb : RatRoom b w) :
    crossWord (u+v+w) a b c =
      decide (c.num * a.num * (b.den : ℤ) ≤ b.num * ((c.den : ℤ)*(a.den : ℤ))) := by
  apply crossWord_eq
  · simp only [Int.natAbs_mul,Int.natAbs_natCast,pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul hc.1 ha.1) hb.2
  · simp only [Int.natAbs_mul,Int.natAbs_natCast,pow_add]
    rw [Nat.mul_comm (2^u*2^v)]
    exact Nat.mul_le_mul hb.1 (Nat.mul_le_mul hc.2 ha.2)

namespace Tuning
variable {m L : ℕ}

def onWord {ι : Type} (w : ℕ) (f : ι → ℚ × ℚ) (c : ℚ) (v : ι) :=
  crossWord w (f v).1 (f v).2 c

/-- Every comparison in the bracket, including the base test, uses
signed modular products at one width fixed before the observation. -/
def wordRow (t : Tuning) (m L : ℕ) (i : Fin (L+3)) : Gates m L :=
  let w := t.crossBits m L
  let B : ℚ := 2^i.val
  { more := fun v => !onWord w stopPair (-(t.start*B)) v
    final := fun v => crossWord w 1 B t.base && onWord w optPair (t.small*B) v
    steer := fun v => onWord w aimPair t.angle v
    band := fun last v right x =>
      let u := (right,v,x)
      let r := t.rateFor i.val last
      onWord w (bandPair last false) r u && onWord w (bandPair last true) (-2*r) u }

def wordKeys (t : Tuning) : Keys := { t.keys with row := t.wordRow }

private theorem base_eq (t : Tuning) (m : ℕ) (i : Fin (L+3)) :
    crossWord (t.crossBits m L) 1 (2^i.val) t.base = decide (t.base ≤ 2^i.val) := by
  have ha : RatRoom (1:ℚ) (resBits m L) := by
    simpa using RatRoom.nat 1 (resBits m L) (Nat.one_le_pow _ _ (by decide))
  have hb : RatRoom ((2:ℚ)^i.val) (gapBits m L) := by
    have h : i.val ≤ gapBits m L := by unfold gapBits posBits resBits; omega
    simpa using RatRoom.nat (2^i.val) _ (Nat.pow_le_pow_right (by decide) h)
  have hc := (span_room t.base).mono (show span t.base ≤ t.rateBits L by
    unfold rateBits fixedBits; omega)
  rw [crossBits,hc.cross ha hb]
  apply decide_eq_decide.mpr
  rw [← cross_iff,mul_one]

private theorem onWord_eq {ι : Type} (t : Tuning) (m L : ℕ) (f : ι → ℚ × ℚ) (c : ℚ) (v : ι)
    (hc : RatRoom c (t.rateBits L)) (ha : RatRoom (f v).1 (resBits m L))
    (hb : RatRoom (f v).2 (gapBits m L)) :
    onWord (t.crossBits m L) f c v = acceptsRat f c v := by
  unfold onWord acceptsRat
  rw [crossBits,hc.cross ha hb]

theorem wordRow_eq (t : Tuning) (m L : ℕ) (i : Fin (L+3)) :
    t.wordRow m L i = t.direct m L i.val := by
  have h1 : RatRoom (1:ℚ) (resBits m L) := by
    simpa using RatRoom.nat 1 (resBits m L) (Nat.one_le_pow _ _ (by decide))
  have hh (v : Datum m L) : RatRoom (qhat v) (gapBits m L) :=
    (pair_room v).1.mono (by unfold gapBits posBits; omega)
  obtain ⟨hs,ho,ha,_⟩ := t.rate_room i false
  apply Gates.ext
  · funext v
    dsimp only [wordRow,direct]
    rw [t.onWord_eq m L stopPair _ v hs h1 (hh v).neg]
  · funext v
    dsimp only [wordRow,direct]
    rw [t.base_eq m i,t.onWord_eq m L optPair _ v ho h1 (hh v)]
  · funext v
    dsimp only [wordRow,direct]
    rw [t.onWord_eq m L aimPair _ v ha (pair_room v).1 (pair_room v).2]
  · funext last v right x
    obtain ⟨_,_,_,hr,hf⟩ := t.rate_room i last
    have hleft := band_room last false (right,v,x)
    have hright := band_room last true (right,v,x)
    dsimp only [wordRow,direct]
    rw [t.onWord_eq m L (bandPair last false) _ (right,v,x) hr hleft.1 hleft.2,
      t.onWord_eq m L (bandPair last true) _ (right,v,x) hf hright.1 hright.2]

theorem wordKeys_eq (t : Tuning) : t.wordKeys = t.keys := by
  apply Keys.ext
  · exact funext fun m => funext fun L => funext fun i => wordRow_eq t m L i
  all_goals rfl

variable {t : Tuning} {R : Rules} (h : t.Models R)
include h

def Models.wiredControl : Control R := ⟨t.wordKeys,t.wordKeys_eq.trans h.keys⟩

theorem Models.wiredControl_eq : h.wiredControl = h.control :=
  Subtype.ext t.wordKeys_eq

end Tuning
end PathPrinting.Electrical.Board
