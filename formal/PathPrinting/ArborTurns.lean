module

public import PathPrinting.ArborWalk
public import PathPrinting.ArborDrive

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor
open Physical

def rates (l : ℕ) : Reader.Counts := (6*(l+1),12*(l+1)+4)

theorem counts_le {n p d l k : ℕ} (H : Physical.Head (Fin n) p d) (hk : 1 ≤ k) :
    k • Reader.shiftCost H l + Reader.readCost H l ≤ k • rates l := by
  have active (x : ℕ) : H.active * x ≤ x := by
    simpa only [one_mul] using Nat.mul_le_mul_right x H.active_le
  have bound (x y z : ℕ) (hz : x + y ≤ z) :
      k * (H.active * x) + H.active * y ≤ k * z := by
    calc
      _ ≤ k * x + k * y :=
        Nat.add_le_add (Nat.mul_le_mul_left k (active x))
          (Nat.mul_le_mul (H.active_le.trans hk) le_rfl)
      _ = k * (x + y) := (Nat.mul_add _ _ _).symm
      _ ≤ _ := Nat.mul_le_mul_left k hz
  simp only [Prod.le_def, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
  simp only [Reader.shiftCost, Reader.readCost, rates, nsmul_eq_mul]
  exact ⟨bound _ _ _ (by omega), bound _ _ _ (by omega)⟩

def basic (u : ℕ) : Reader.Counts := (2*wireRate u + 136*u,6)

theorem Front.extra_le {n p : ℕ} (R : Front n p)
    {H : Physical.Head (Fin n) p R.span} {z : Ripple.Bill}
    (hu : 20 ≤ digits n) (hw : R.span ≤ 27*digits n)
    (hr : H.rotations ≤ 4*R.span) (he : z.extra ≤ wireRate (digits n)) (ht : 1 ≤ z.turns) :
    R.extra H z ≤ z.turns • basic (digits n) := by
  have hl := R.loader.bound
  have hs : z.toggles ≤ z.extra := by unfold Ripple.Bill.extra; omega
  have h₁ : R.loader.price + 1 + z.extra + z.toggles ≤
      z.turns*(2*wireRate (digits n) + 28*digits n) :=
    le_trans (by omega : _ ≤ 2*wireRate (digits n) + 28*digits n) (Nat.le_mul_of_pos_left _ ht)
  have h₂ := Nat.mul_le_mul_left z.turns (by omega : H.rotations ≤ 108*digits n)
  simp only [Prod.le_def,Prod.smul_fst,Prod.smul_snd]
  simp only [extra,basic,nsmul_eq_mul,Nat.cast_id]
  refine ⟨(Nat.add_le_add h₁ h₂).trans ?_,by omega⟩
  rw [← Nat.mul_add]
  exact Nat.mul_le_mul_left _ (by omega)

theorem Line.span_le {n a D : ℕ} {X : Type} (L : Line n a X) (hD : D ≤ population n)
    (ha : a+22 ≤ digits n) (h : L.Ready) (hu : 0 < digits n) :
    (L.front (Nat.clog 2 D) hu).span ≤ 27*digits n := by
  have hp : Nat.clog 2 D ≤ digits n := Nat.clog_mono_right 2 hD
  have hq : Nat.log 2 L.height ≤ 21*digits n :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (h.dyadic.ge.trans h.height)
  have h22 : 22 ≤ digits n := (Nat.le_add_left 22 a).trans ha
  have hw : digits n+1+(Nat.clog 2 D+Nat.log 2 L.height) ≤ 27*digits n := by omega
  unfold Line.front
  cases L.pins with
  | one x g => exact hw
  | two x y neg =>
    rw [Front.choose]
    split
    · exact le_rfl
    · exact hw

theorem Line.room {n a D r l : ℕ} {X A : Type} [Fintype A] (L : Line n a X)
    (hD : D ≤ population n) (ha : a+22 ≤ digits n) (h : L.Ready) (hu : 0 < digits n)
    (hA : Fintype.card A ≤ 2^(2*digits n)) :
    Fintype.card (Bool × A × (L.front (Nat.clog 2 D) hu).Floor L.width L.stages r l) ≤
      2^(187*digits n+r*(l+1)) := by
  obtain ⟨_,_,_,hb,hk⟩ := L.budget ha h
  exact Physical.bay_width (by omega) hb hk (L.span_le hD ha h hu) hA

end PathPrinting.Forest.Arbor
