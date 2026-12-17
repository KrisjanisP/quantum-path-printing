module

public import PathPrinting.ArborLamp
public import PathPrinting.ArborBeaconSpace

@[expose] public section
noncomputable section
namespace PathPrinting.Physical.Halo
open Blocks.Triad

/-- Scratch for the XOR word, its equality test, both endpoint validity
tests, both blank tests, and flags including the loader coin. -/
abbrev ReadBank (u d p q b k : ℕ) :=
  Word d × Hear d × (Fin 2 → Hear (u+1) × Hear (p+q+1)) × Hear b × Hear k × Word 12

theorem card_readBank (u d p q b k : ℕ) (hu : 22 ≤ u) (hd : d ≤ 27*u)
    (hp : p+q ≤ 27*u) (hb : b ≤ 33*u) (hk : k ≤ 32*u) :
    Fintype.card (ReadBank u d p q b k) ≤ 2^(180*u) := by
  have hHear (j : ℕ) : Fintype.card (Hear j) = 2^(j+2) := by
    simp only [Hear, SeedWalk.Ladder.Bank, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_bool, ← pow_succ]
  have hWord (j : ℕ) : Fintype.card (Word j) = 2^j := by
    simp only [Word, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  unfold ReadBank
  simp only [Fintype.card_prod, hHear, hWord, Fintype.card_fun, Fintype.card_fin]
  simp only [← pow_add, ← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  omega

end PathPrinting.Physical.Halo

namespace PathPrinting.Forest.Arbor
open Physical
open scoped Classical

set_option synthInstance.maxSize 2048
variable {n a D r l : ℕ} {s t : Fin n} {ha : a+22 ≤ digits n}
  {G : SimpleGraph (Fin n)} {A T Z : Type} [Fintype A] [DecidableEq A] [Fintype Z]
  {B : Adapter (Fin n) A (Nat.clog 2 D) r l} {O : A → Word r}
  {R : Rig s t ha D} {hr : G.Reachable s t} {hne : s ≠ t} {hD : D ≤ population n}
  {P : Selector.Pinout (digits n) B} {C : Chip (naming n) B T Z}
  {price : ℕ → ℝ} {δ : ℝ}

/-- The whole Studio together with the measured readout scratch. -/
abbrev Theater (Z : Type) (q d b k : ℕ) (hne : s ≠ t) (S : Console s t ha D)
    (B : Adapter (Fin n) A (Nat.clog 2 D) r l) (O : A → Word r)
    (m : Scratch (digits n)) (K M : ℕ) :=
  Studio Z q d hne S B O m K M × Halo.ReadBank (digits n) d (Nat.clog 2 D) q b k

theorem Protected.theater {L : Ingress.Leads P C} (v : Protected R hr hne hD price δ L O)
    (m : Scratch (digits n)) {K M : ℕ} (hk : K ≤ population n) (hm : M ≤ 2*(population n)^2)
    {q d b k : ℕ} (hp : Nat.clog 2 D + q ≤ 27*digits n) (hd : d ≤ 27*digits n)
    (hb : b ≤ 33*digits n) (hk' : k ≤ 32*digits n) :
    Fintype.card (Theater Z q d b k hne R.console B O m K M) ≤
      2^((activeWidth a+1550+2*a+4*l)*digits n + 2*(r*(l+1))) := by
  have hu : 22 ≤ digits n := by omega
  unfold Theater
  rw [Fintype.card_prod]
  refine (Nat.mul_le_mul (v.studio m hk hm hp hd)
    (Halo.card_readBank (digits n) d (Nat.clog 2 D) q b k hu hd hp hb hk')).trans ?_
  rw [← pow_add]
  apply le_of_eq
  congr 1
  ring

end PathPrinting.Forest.Arbor
