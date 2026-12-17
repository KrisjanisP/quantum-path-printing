module

public import PathPrinting.MaskLaw
public import Mathlib.FieldTheory.Finite.GaloisField

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Thin

theorem character {r : ℕ} (hr : r ≠ 0) :
    ∃ χ : GaloisField 2 r → ℝ, χ 0 = 1 ∧
      (∀ a b, χ (a+b) = χ a * χ b) ∧ (∃ t, χ t = -1) ∧ (∀ t, χ t = 1 ∨ χ t = -1) := by
  let b := Module.finBasisOfFinrankEq (ZMod 2) (GaloisField 2 r) (GaloisField.finrank 2 hr)
  let j : Fin r := ⟨0,Nat.pos_of_ne_zero hr⟩
  let s (x : ZMod 2) : ℝ := if x = 0 then 1 else -1
  have add (x y : ZMod 2) : s (x+y) = s x * s y := by
    have vals : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    have he : (1:ZMod 2)+1 = 0 := by decide
    rcases vals x with rfl|rfl <;> rcases vals y with rfl|rfl <;> simp [s,he]
  refine ⟨fun x => s (b.coord j x),by simp [s],fun x y => ?_,⟨b j,?_⟩,fun x => ?_⟩
  · simp only [map_add,add]
  · simp [s,Module.Basis.coord_apply]
  · dsimp only [s]; split <;> simp

/-- A single layer has exactly 2r seed bits. This is a statistical
existence result; the equivalence need not be an efficient codec. -/
theorem mask_exists {I : Type} {d r m : ℕ} (hr : r ≠ 0)
    (idx : I × Fin d → ℕ) (hi : Function.Injective idx) (hm : ∀ i, idx i < m) :
    ∃ b : (Fin (r+r) → Bool) → I → Bool,
      Moments (flag b) ((1/2:ℝ)^d) ((m:ℝ)*2^r) := by
  classical
  let F := GaloisField 2 r
  let _ : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card F = 2^r := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card _ _ hr
  let e : (Fin (r+r) → Bool) ≃ F × F := Fintype.equivOfCardEq (by
    rw [Fintype.card_prod,hcard,Fintype.card_pi_const,Fintype.card_bool,pow_add])
  obtain ⟨χ,hz,ha,hn,hs⟩ := character hr
  have h := (field_moments χ hz ha hn hs idx hi hm).relabel e
  rw [hcard,Nat.cast_pow,Nat.cast_ofNat] at h
  exact ⟨fun z => unhit (bitSign χ idx) (e z),h⟩

end PathPrinting.Blocks.Thin
