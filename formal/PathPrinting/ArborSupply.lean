module

public import PathPrinting.ArborWeave

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor
open Physical
open scoped Classical

set_option synthInstance.maxSize 2048
variable {n a D r l : ℕ} {s t : Fin n} {ha : a+22 ≤ digits n}
  {G : SimpleGraph (Fin n)} {A : Type} [Fintype A] [DecidableEq A]
  {B : Adapter (Fin n) A (Nat.clog 2 D) r l} {O : A → Word r}
  {R : Rig s t ha D} {hr : G.Reachable s t} {hne : s ≠ t} {hD : D ≤ population n}
  {price : ℕ → ℝ} {δ : ℝ} {T Z : Type} [Fintype Z] {C : Chip (naming n) B T Z}

abbrev Bench (Z : Type) (hne : s ≠ t) (S : Console s t ha D)
    (B : Adapter (Fin n) A (Nat.clog 2 D) r l) (O : A → Word r)
    (m : Scratch (digits n)) (K M : ℕ) :=
  Loom hne S B O m K M × Z × Word (27*digits n)

theorem Connected.bench {P : Selector.Pinout (digits n) B}
    (v : Connected R hr hne hD price δ P O) (hc : C.Fits) (m : Scratch (digits n))
    {K M : ℕ} (hk : K ≤ population n) (hm : M ≤ 2*(population n)^2) :
    Fintype.card (Bench Z hne R.console B O m K M) ≤
      2^((activeWidth a+930+4*l)*digits n + r*(l+1)) := by
  have hp : Nat.clog 2 D ≤ digits n := Nat.clog_mono_right 2 hD
  have hu : 22 ≤ digits n := by omega
  have h₁ : 3*digits n+8 ≤ 4*digits n := by omega
  have h₂ : 5*digits n+4*Nat.clog 2 D+6 ≤ 12*digits n := by omega
  have hw : Chip.width (digits n) (Nat.clog 2 D) l ≤ (12+4*l)*digits n := by
    unfold Chip.width
    calc
      _ ≤ (4*digits n)*l+12*digits n := Nat.add_le_add (Nat.mul_le_mul_right l h₁) h₂
      _ = _ := by ring
  have hword : Fintype.card (Word (27*digits n)) = 2^(27*digits n) := by simp [Word]
  unfold Bench
  rw [Fintype.card_prod,Fintype.card_prod (α := Z),hword]
  refine (Nat.mul_le_mul (v.space m K M hk hm)
    (Nat.mul_le_mul_right _ (hc.room.trans (Nat.pow_le_pow_right (by decide) hw)))).trans ?_
  rw [← pow_add,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  exact le_of_eq (by ring)

theorem spread_le (ha : a+22 ≤ digits n) (hD : D ≤ population n) (l : ℕ) :
    spread n D l ≤ 40*(l+1)*digits n := by
  have hp : Nat.clog 2 D ≤ digits n := Nat.clog_mono_right 2 hD
  have hu : 22 ≤ digits n := by omega
  have hl : 4*(8*digits n+Nat.clog 2 D+15) ≤ 40*digits n := by omega
  have hc : 2*(5*digits n+Nat.clog 2 D+5+1)+27*digits n ≤ 40*digits n := by omega
  unfold spread Chip.factor Chip.delay
  calc
    _ = l*(4*(8*digits n+Nat.clog 2 D+15)) +
        (2*(5*digits n+Nat.clog 2 D+5+1)+27*digits n) := by ring
    _ ≤ l*(40*digits n)+40*digits n := Nat.add_le_add (Nat.mul_le_mul_left l hl) hc
    _ = _ := by ring

end PathPrinting.Forest.Arbor
