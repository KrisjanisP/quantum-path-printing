module

public import PathPrinting.ShotMagnitude
public import PathPrinting.ShotDirect

@[expose] public section
namespace PathPrinting.Electrical.Board

def resBits (m L : ℕ) := L + (Nat.clog 2 (m+1) + Nat.clog 2 (m+1))
def posBits (m L : ℕ) := 3 * resBits m L + 3
def gapBits (m L : ℕ) := 2 * posBits m L + 1

variable {m L : ℕ}

theorem qres_room (v : Datum m L) (a : Sample m) :
    RatRoom (qres (heightOf v) a) (resBits m L) := by
  have hp := Nat.le_pow_clog (by decide : 1 < 2) (m+1)
  have ⟨_,hn,hd⟩ := frac_bounds a
  have hH : heightOf v ≤ 2^L := Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ v.1.isLt)
  exact (RatRoom.nat _ _ hH).mul
    ((RatRoom.nat _ _ (hn.trans (hd.trans hp))).div (RatRoom.nat _ _ (hd.trans hp)))

theorem qpos_room (v : Datum m L) (x : Triple m) :
    RatRoom (qpos (heightOf v) x) (posBits m L) := by
  have ht : RatRoom 2 1 := by simpa using RatRoom.nat 2 1 (by decide)
  apply ((((qres_room v x.1).add (qres_room v x.2.1)).sub (qres_room v x.2.2)).div ht).mono
  unfold posBits
  omega

private theorem width_order (m L : ℕ) : resBits m L ≤ posBits m L ∧
    posBits m L ≤ gapBits m L := by
  unfold gapBits posBits
  omega

theorem pair_room (v : Datum m L) :
    RatRoom (qhat v) (resBits m L) ∧ RatRoom (aimPair v).2 (gapBits m L) := by
  have h := qres_room v v.2.1
  have hz : RatRoom (qz v) (posBits m L) := qpos_room v _
  have ha := width_order m L
  refine ⟨h,?_⟩
  change RatRoom (min (qz v) (qhat v - qz v)) _
  rcases min_choice (qz v) (qhat v - qz v) with he|he <;> rw [he]
  · exact hz.mono ha.2
  · exact (h.sub hz).mono (by unfold gapBits; omega)

theorem band_room (last far : Bool) (i : Point m L) :
    RatRoom (bandPair last far i).1 (resBits m L) ∧
    RatRoom (bandPair last far i).2 (gapBits m L) := by
  have hf : RatRoom (spanFactor last i.2.1) (resBits m L) := by
    cases last
    · exact (pair_room i.2.1).1
    · simpa [spanFactor] using RatRoom.nat 1 (resBits m L) (by exact Nat.one_le_pow _ _ (by decide))
  have hd : RatRoom (displacement i) (gapBits m L) := by
    have ha := qpos_room i.2.1 i.2.2
    have hz : RatRoom (qz i.2.1) (posBits m L) := qpos_room i.2.1 _
    unfold displacement
    dsimp only
    split
    · exact (ha.sub hz).mono (by unfold gapBits; omega)
    · exact (hz.sub ha).mono (by unfold gapBits; omega)
  exact ⟨hf,by cases far; exact hd; exact hd.neg⟩

namespace Tuning

def span (a : ℚ) := Nat.clog 2 (max a.num.natAbs a.den)

/-- Depends only on the fixed rational coefficients, never on a draw. -/
def fixedBits (t : Tuning) :=
  span t.start + span t.small + span t.base + span t.angle + span t.width + span (t.angle/128)

def rateBits (t : Tuning) (L : ℕ) := t.fixedBits + L + 3
def crossBits (t : Tuning) (m L : ℕ) := t.rateBits L + resBits m L + gapBits m L

theorem span_room (a : ℚ) : RatRoom a (span a) :=
  max_le_iff.mp (Nat.le_pow_clog (by decide : 1 < 2) _)

theorem rate_room (t : Tuning) (i : Fin (L+3)) (last : Bool) :
    RatRoom (-(t.start*2^i.val)) (t.rateBits L) ∧
    RatRoom (t.small*2^i.val) (t.rateBits L) ∧
    RatRoom t.angle (t.rateBits L) ∧
    RatRoom (t.rateFor i.val last) (t.rateBits L) ∧
    RatRoom (-2*t.rateFor i.val last) (t.rateBits L) := by
  have hj : RatRoom (2^i.val) i.val := by simpa using RatRoom.nat (2^i.val) i.val le_rfl
  have hd : RatRoom (-2) 1 := by simpa using (RatRoom.nat 2 1 (by decide)).neg
  have hr : RatRoom (t.rateFor i.val last) (t.fixedBits+L+2) := by
    cases last
    · exact (span_room (t.angle/128)).mono (by unfold fixedBits; omega)
    · exact ((span_room t.width).mul hj).mono (by unfold fixedBits; omega)
  refine ⟨((span_room t.start).mul hj).neg.mono ?_,((span_room t.small).mul hj).mono ?_,
    (span_room t.angle).mono ?_,hr.mono ?_,(hd.mul hr).mono ?_⟩ <;>
    unfold rateBits fixedBits <;> omega

theorem crossBits_le (t : Tuning) (N : ℕ) (hN : 1 ≤ N) :
    t.crossBits (N^200) (5*N) + 2 ≤ t.fixedBits + 2852*N := by
  have hc : Nat.clog 2 (N^200+1) ≤ 200*N := by
    rw [Nat.clog_le_iff_le_pow (by decide),Nat.mul_comm 200,pow_mul]
    exact Nat.pow_lt_pow_left Nat.lt_two_pow_self (by decide)
  unfold crossBits rateBits gapBits posBits resBits
  omega

end Tuning
end PathPrinting.Electrical.Board
