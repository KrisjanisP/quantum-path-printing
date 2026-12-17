module

public import PathPrinting.ArborScreenBounds
public import PathPrinting.ArborSupply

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

abbrev Workshop (Z : Type) (q : ℕ) (hne : s ≠ t) (S : Console s t ha D)
    (B : Adapter (Fin n) A (Nat.clog 2 D) r l) (O : A → Word r)
    (m : Scratch (digits n)) (K M : ℕ) :=
  Loom hne S B O m K M ×
    Ingress.Tray Z (Screen.Store (population n) a) (digits n) (Nat.clog 2 D) q

theorem Connected.workshop {P : Selector.Pinout (digits n) B}
    (v : Connected R hr hne hD price δ P O) (hc : C.Fits) (m : Scratch (digits n))
    {K M : ℕ} (hk : K ≤ population n) (hm : M ≤ 2*(population n)^2)
    {q : ℕ} (hq : q ≤ 27*digits n) :
    Fintype.card (Workshop Z q hne R.console B O m K M) ≤
      2^((activeWidth a+1100+2*a+4*l)*digits n + r*(l+1)) := by
  have hp : Nat.clog 2 D ≤ digits n := Nat.clog_mono_right 2 hD
  have hu : 22 ≤ digits n := by omega
  have h₁ : 3*digits n+8 ≤ 4*digits n := by omega
  have h₂ : 5*digits n+4*Nat.clog 2 D+6 ≤ 12*digits n := by omega
  have hw : Chip.width (digits n) (Nat.clog 2 D) l ≤ (12+4*l)*digits n := by
    unfold Chip.width
    calc
      _ ≤ (4*digits n)*l+12*digits n := Nat.add_le_add (Nat.mul_le_mul_right l h₁) h₂
      _ = _ := by ring
  have hz : Fintype.card Z ≤ 2^((12+4*l)*digits n) :=
    hc.room.trans (Nat.pow_le_pow_right (by decide) hw)
  have hb : 6*digits n+9*Nat.clog 2 D+4*q+11 ≤ 124*digits n := by omega
  unfold Workshop Ingress.Tray
  rw [Fintype.card_prod,Fintype.card_prod (α := Ingress.Bank (digits n) (Nat.clog 2 D) q),
    Ingress.card_bank,Fintype.card_prod (α := Z)]
  refine (Nat.mul_le_mul (v.space m K M hk hm)
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hb)
      (Nat.mul_le_mul hz (Screen.card_store (n := population n) ha)))).trans ?_
  rw [← pow_add,← pow_add,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  calc
    _ = (activeWidth a+1087+2*a+4*l)*digits n + r*(l+1) := by ring
    _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _

end PathPrinting.Forest.Arbor
