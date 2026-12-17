module

public import PathPrinting.PortalSizes

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Portal
open Electrical SimpleGraph Balls Paid Inspection

private theorem pow_bits_mono {a b : ℕ} (h : a ≤ b) : 2^a ≤ (2 : ℕ)^b :=
  Nat.pow_le_pow_right (by decide) h

namespace Storage

theorem prod_pow {X Y : Type} [Fintype X] [Fintype Y] {a b : ℕ}
    (hx : Fintype.card X ≤ 2^a) (hy : Fintype.card Y ≤ 2^b) :
    Fintype.card (X × Y) ≤ 2^(a+b) := by
  rw [Fintype.card_prod, pow_add]
  exact Nat.mul_le_mul hx hy

theorem option_pow {X : Type} [Fintype X] {a : ℕ}
    (h : Fintype.card X ≤ 2^a) : Fintype.card (Option X) ≤ 2^(a+1) := by
  rw [Fintype.card_option, pow_succ, Nat.mul_two]
  have := Nat.one_le_pow a 2 (by decide)
  omega

theorem sum_pow {X Y : Type} [Fintype X] [Fintype Y] {a : ℕ}
    (hx : Fintype.card X ≤ 2^a) (hy : Fintype.card Y ≤ 2^a) :
    Fintype.card (X ⊕ Y) ≤ 2^(a+1) := by
  rw [Fintype.card_sum, pow_succ, Nat.mul_two]
  exact Nat.add_le_add hx hy

theorem row_pow {X : Type} [Fintype X] {a d : ℕ}
    (h : Fintype.card X ≤ 2^a) : Fintype.card (Fin d → X) ≤ 2^(a*d) := by
  rw [Fintype.card_fun, Fintype.card_fin, pow_mul]
  exact Nat.pow_le_pow_left h d

end Storage
open Storage

/-- The saved portal clock, desk rows and replay stack fit the stage bit bound. -/
theorem stage_bits {c : Sheet} {n : ℕ} {P : Settings} (hf : c.Fits n)
    (hp : P.clocks+1 ≤ 2^(40*c.h)) :
    Nat.card {t : Stage c n P // SmallStage c n P t} ≤ 2^(2000*(c.w+1)*c.h^2) := by
  obtain ⟨hb,hk⟩ := stage_sizes hf
  let s := (c.w+1)*c.h^2
  have hw := hf.wide
  have hl := hf.depth
  have hh2 : c.h ≤ c.h^2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have hh2s : c.h^2 ≤ s := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hhs : c.h ≤ s := hh2.trans hh2s
  have hv : Fintype.card (Fin n) ≤ 2^c.h := by simpa only [Fintype.card_fin] using hf.pins
  have hpair : Fintype.card (Fin n × Fin n) ≤ 2^(2*c.h) := by
    simpa only [two_mul] using prod_pow hv hv
  have hedge : Fintype.card (Sym2 (Fin n)) ≤ 2^(2*c.h) :=
    (Fintype.card_le_of_surjective _ (Sym2.mk_surjective (α := Fin n))).trans hpair
  have hfilter : Fintype.card (FilterRow c n) ≤ 2^(3*s) := by
    apply (row_pow (option_pow hedge)).trans
    apply pow_bits_mono
    calc
      (2*c.h+1)*c.w ≤ (3*c.h^2)*(c.w+1) :=
        Nat.mul_le_mul (by omega) (Nat.le_succ _)
      _ = 3*s := by dsimp [s]; ring
  have harc : Fintype.card (Option (Fin n × Fin n × Option (c.Seed n))) ≤ 2^(352*c.h^2) :=
    (option_pow (prod_pow hv (prod_pow hv (option_pow hf.seed)))).trans
      (pow_bits_mono (by omega))
  have harcs : Fintype.card (ArcRow c n) ≤ 2^(704*s) := by
    have he : 352*c.h^2*width c.w = 704*s := by unfold width; dsimp [s]; ring
    simpa only [ArcRow, he] using (row_pow (d := width c.w) harc)
  have hd : Fintype.card (Fin (c.l+1)) ≤ 2^c.h := by
    rw [Fintype.card_fin]
    exact (Nat.succ_le_succ hl).trans (Nat.succ_le_of_lt Nat.lt_two_pow_self)
  have hb' : Fintype.card (Fin (c.B+1)) ≤ 2^(32*c.h) := by
    simpa only [Fintype.card_fin] using hb
  have hentry : Fintype.card (Gauge.StackEntry (Fin n) c.B c.l) ≤ 2^(35*c.h+1) :=
    sum_pow (hv.trans (pow_bits_mono (by omega)))
      ((prod_pow hd (prod_pow hb' hpair)).trans (pow_bits_mono (by omega)))
  have hcell : Fintype.card (Option (Gauge.StackEntry (Fin n) c.B c.l)) ≤ 2^(37*c.h) :=
    (option_pow hentry).trans (pow_bits_mono (by omega))
  have hstack : Fintype.card (StackCode c n) ≤ 2^(111*c.h^2) := by
    apply (row_pow hcell).trans
    apply pow_bits_mono
    calc
      (37*c.h)*(2*c.l+1) ≤ (37*c.h)*(3*c.h) := Nat.mul_le_mul_left _ (by omega)
      _ = 111*c.h^2 := by ring
  have htick : Fintype.card (Fin (c.ticks n+1)) ≤ 2^(40*c.h) := by
    simpa only [Fintype.card_fin] using hk
  have hrun : Fintype.card (Option (c.Seed n × Fin (c.ticks n+1) × StackCode c n)) ≤ 2^(500*s) :=
    (option_pow (prod_pow hf.seed (prod_pow htick hstack))).trans (pow_bits_mono (by omega))
  have hdesk : Fintype.card (DeskCode c n) ≤ 2^(1207*s+1) := by
    apply sum_pow (hpair.trans (pow_bits_mono (by omega)))
    exact (prod_pow hfilter (prod_pow harcs hrun)).trans (pow_bits_mono (by omega))
  have hclock : Fintype.card (Fin (P.clocks+1)) ≤ 2^(40*c.h) := by
    simpa only [Fintype.card_fin] using hp
  apply (stage_card c n P).trans
  apply (option_pow (prod_pow hclock hdesk)).trans
  rw [Nat.mul_assoc]
  exact pow_bits_mono (by change 40*c.h+(1207*s+1)+1 ≤ 2000*s; omega)

end PathPrinting.Blocks.Portal
