module

public import PathPrinting.OuterCode
public import PathPrinting.PortalBits

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Outer
open Portal.Storage

private theorem pow_mono {a b : ℕ} (h : a ≤ b) : 2^a ≤ (2 : ℕ)^b :=
  Nat.pow_le_pow_right (by decide) h

/-- The saved writer stack and at most one active run fit the outer bit bound. -/
theorem work_bits {V E : Type} [Fintype V] [Fintype E] {M : E → Type}
    (c : Engine V E M) (d : ℕ) (R : ∀ e, M e → Prop) {w h : ℕ}
    (hh : 8 ≤ h) (hv : Fintype.card V ≤ 2^h) (he : Fintype.card E ≤ 2^h)
    (hd : d+1 ≤ 2^(4*h)) (hs : 2*d+1 ≤ 10*(w+1)*h)
    (ht : ∀ e, c.limit e+1 ≤ 2^(50*h)) (hf : ∀ e, Finite {t // R e t})
    (hr : ∀ e, Nat.card {t // R e t} ≤ 2^(2000*(w+1)*h^2)) :
    Finite {t // Small c d R t} ∧ Nat.card {t // Small c d R t} ≤ 2^(2300*(w+1)*h^2) := by
  classical
  let _ : ∀ e, Fintype {t : M e // R e t} := fun e => @Fintype.ofFinite _ (hf e)
  let s := (w+1)*h^2
  have hhs : h ≤ s := calc
    h ≤ h^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
    _ ≤ s := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hfin : Fintype.card (Fin (d+1)) ≤ 2^(4*h) := by
    simpa only [Fintype.card_fin] using hd
  have hstart : Fintype.card (Fin (d+1) × V × V) ≤ 2^(6*h) :=
    (prod_pow hfin (prod_pow hv hv)).trans (pow_mono (by omega))
  have hsubmit : Fintype.card (E × V × V × V × V) ≤ 2^(6*h) :=
    (prod_pow he (prod_pow hv (prod_pow hv (prod_pow hv hv)))).trans
      (pow_mono (by omega))
  have hitem : Fintype.card (Item V E d) ≤ 2^(7*h) :=
    (sum_pow hstart hsubmit).trans (pow_mono (by omega))
  have hcell : Fintype.card (Option (Item V E d)) ≤ 2^(8*h) :=
    (option_pow hitem).trans (pow_mono (by omega))
  have hstack : Fintype.card (Row V E d) ≤ 2^(80*s) := by
    apply (row_pow hcell).trans
    apply pow_mono
    calc
      (8*h)*(2*d+1) ≤ (8*h)*(10*(w+1)*h) := Nat.mul_le_mul_left _ hs
      _ = 80*s := by dsimp [s]; ring
  have hfiber (e : E) :
      Fintype.card (Fin (c.limit e+1) × {t : M e // R e t}) ≤ 2^(50*h+2000*s) := by
    have hclock : Fintype.card (Fin (c.limit e+1)) ≤ 2^(50*h) := by
      simpa only [Fintype.card_fin] using ht e
    have hrun : Fintype.card {t : M e // R e t} ≤ 2^(2000*s) := by
      simpa only [Nat.card_eq_fintype_card, s, Nat.mul_assoc] using hr e
    exact prod_pow hclock hrun
  have hsigma :
      Fintype.card (Σ e, Fin (c.limit e+1) × {t : M e // R e t}) ≤
        2^(h+(50*h+2000*s)) := by
    rw [Fintype.card_sigma, pow_add]
    refine le_trans ?_ (Nat.mul_le_mul_right (2^(50*h+2000*s)) he)
    simpa only [Finset.card_univ, Nat.nsmul_eq_mul] using
      (Finset.sum_le_card_nsmul Finset.univ
        (fun e : E => Fintype.card (Fin (c.limit e+1) × {t : M e // R e t}))
        (2^(50*h+2000*s)) (fun e _ => hfiber e))
  have hactive :
      Fintype.card (Option (V × V × V × V × (Σ e, Fin (c.limit e+1) × {t : M e // R e t}))) ≤
        2^(2060*s) :=
    (option_pow (prod_pow hv (prod_pow hv (prod_pow hv (prod_pow hv hsigma))))).trans
      (pow_mono (by omega))
  have hcode : Fintype.card (Code c d R) ≤ 2^(2300*s) :=
    (sum_pow (hstart.trans (pow_mono (by omega))) (prod_pow hstack hactive)).trans
      (pow_mono (by omega))
  refine ⟨Finite.of_injective _ (encodeWork_injective c d R),
    (Nat.card_le_card_of_injective _ (encodeWork_injective c d R)).trans ?_⟩
  simpa only [Nat.card_eq_fintype_card, s, Nat.mul_assoc] using hcode

end PathPrinting.Blocks.Outer
