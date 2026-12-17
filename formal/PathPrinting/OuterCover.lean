module

public import PathPrinting.OuterPoly

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Outer
open Thin.Grid Inspection

private theorem width_factor_le {X w : ℕ} (hx : 3 ≤ X) (hw : w+1 ≤ X) :
    FitsPow X (3*w+1) 3 :=
  ((FitsPow.one hx).mul (FitsPow.one (show w ≤ X by omega))).add
    (FitsPow.one (show 1 ≤ X by omega)) (by omega)

private theorem slack_span_le {X w h : ℕ} (hx : 1048576 ≤ X)
    (hw : w+1 ≤ X) (hh : h ≤ X) :
    FitsPow X (Sheet.slackCap h) 10 ∧ FitsPow X (Sheet.spanCap w h) 16 := by
  have h₁ := FitsPow.one hh
  have h₄ := (FitsPow.one (show 4 ≤ X by omega)).mul h₁
  have h₃₂ := (FitsPow.one (show 32 ≤ X by omega)).mul h₁
  have h₃₃ := (FitsPow.one (show 33 ≤ X by omega)).mul h₁
  have hs : FitsPow X (Sheet.slackCap h) 10 := h₄.mul ((h₃₂.mul (h₃₃.pow 2)).mul h₃₂)
  exact ⟨hs, ((width_factor_le (by omega) hw).mul hs).pad (by omega) (by decide)⟩

theorem cover_le {w b U : ℕ} (hu : FitsPow (base w b) U 34) :
    FitsPow (base w b) (Sheet.spanCap w (bits b)) 16 ∧
    FitsPow (base w b) (Sheet.lengthFactor w (bits b)) 20 ∧
    FitsPow (base w b) (Portal.spread w (bits b)) 32 ∧
    FitsPow (base w b) (Sheet.multiplier w (bits b) U) 128 := by
  let X := base w b
  obtain ⟨hx,hw,hh⟩ : 1048576 ≤ X ∧ w+1 ≤ X ∧ bits b ≤ X := base_bounds w b
  have hx₂ : 2 ≤ X := by omega
  have h₁ := FitsPow.one (show 1 ≤ X by omega)
  have h₂ := FitsPow.one hx₂
  have h₄ := FitsPow.one (show 4 ≤ X by omega)
  have h₈ := FitsPow.one (show 8 ≤ X by omega)
  have hw₁ := FitsPow.one hw
  obtain ⟨hs,hsp⟩ := slack_span_le hx hw hh
  have hlen : FitsPow X (Sheet.lengthFactor w (bits b)) 20 :=
    (((FitsPow.one (show 512 ≤ X by omega)).mul hw₁).mul hsp).pad hx₂ (by decide)
  have hext := h₄.mul (h₁.add (hw₁.mul hlen) hx₂)
  have hspr : FitsPow X (Portal.spread w (bits b)) 32 :=
    (hext.mul ((FitsPow.one (show 32 ≤ X by omega)).mul hw₁)).pad hx₂ (by decide)
  have hvol {u i : ℕ} (hf : FitsPow X u i) :
      FitsPow X (Sheet.volumeCap w (bits b) u) (23+i) := by
    have hterm := (h₈.mul (h₂.mul hsp)).mul hf
    have hall := h₁.add ((width_factor_le (by omega) hw).mul (hs.add hterm hx₂)) hx₂
    exact hall.pad hx₂ (by omega)
  have hwidth :=
    (h₂.mul (FitsPow.one (show w ≤ X by omega))).add
      (FitsPow.one (show 3 ≤ X by omega)) hx₂
  have hmul := (hvol h₁).mul (hwidth.mul (hvol hu))
  exact ⟨hsp,hlen,hspr,hmul.pad hx₂ (by decide)⟩

theorem samples_le {w b n : ℕ} (hn : n ≤ 2^b) (hw : w+1 ≤ 2^b) :
    Sheet.samples w (bits b) n (1024*bits b) ≤ 2^(256*bits b) := by
  let X : ℕ := 2^bits b
  have hx : 1048576 ≤ X :=
    Nat.pow_le_pow_right (n := 2) (by decide) (by unfold bits; omega : 20 ≤ bits b)
  have hx₂ : 2 ≤ X := by omega
  have hh : bits b ≤ X := Nat.lt_two_pow_self.le
  have hh₁ := FitsPow.one hh
  have hn₁ : FitsPow X n 1 := FitsPow.one (grid_input hn)
  have h₁ := FitsPow.one (show 1 ≤ X by omega)
  obtain ⟨_,hsp⟩ := slack_span_le hx (grid_input hw) hh
  have hB := (FitsPow.one (show 5 ≤ X by omega)).mul hsp
  have hd := ((hh₁.add hh₁ hx₂).add hh₁ hx₂).add h₁ hx₂
  have hk := (((FitsPow.one (show 1024 ≤ X by omega)).mul hh₁).add h₁ hx₂).mul
    (FitsPow.one hx₂)
  have hs := h₁.add ((hh₁.mul hn₁).mul (((hB.mul (hB.add h₁ hx₂)).mul hd).mul hk)) hx₂
  change Sheet.samples w (bits b) n (1024*bits b) ≤ (2^bits b)^46 at hs
  rw [← pow_mul] at hs
  exact hs.trans (Nat.pow_le_pow_right (by decide) (by omega))

end PathPrinting.Blocks.Outer
