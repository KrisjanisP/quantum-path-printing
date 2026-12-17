module

public import PathPrinting.MaskFit
public import PathPrinting.MaskRisk

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Thin.Grid
open Kruskal Electrical SimpleGraph Paid

theorem amplified {h : ℕ} (hh : 1 ≤ h) :
    h*(2/(2:ℝ)^(20*h))+(1/2:ℝ)^h ≤ 2/(2:ℝ)^h := by
  have hl : (h:ℝ)*2 ≤ (2:ℝ)^(19*h) := by
    have hs : (h:ℝ) ≤ 2^h := by exact_mod_cast (Nat.lt_two_pow_self (n := h)).le
    apply (mul_le_mul_of_nonneg_right hs (by norm_num : (0:ℝ) ≤ 2)).trans
    rw [← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  rw [← mul_div_assoc,one_div_pow,show 20*h = 19*h+h by omega,pow_add]
  apply le_trans (add_le_add (div_le_div_of_nonneg_right hl (by positivity)) le_rfl)
  rw [div_mul_eq_div_div,div_self (by positivity),← add_div]
  norm_num

variable {c : Grid} {h : ℕ}

def bitsBound (w h : ℕ) := 1038336*(w+1)*h^2

/-- Quantify over all graphs after choosing a single implementation
of the layer law and both tape lengths. Cost is in the Shot ledger. -/
def Works (s : c.Station) (h : ℕ) [NeZero c.n] : Prop :=
  tape s ≤ bitsBound c.w h ∧
  ∀ (C : Dial (Fin c.n)) (G : SimpleGraph (Fin c.n)) (x y : Fin c.n),
    Builds (Shot G C.c) (s.run C G x y h) ∧
    Bound (s.run C G x y h) (h*(tape s+c.calls*C.stride)) ∧
    ∀ A, Tuned G x y C.c c.radius C.P C.i A →
      Bounded (core G x y) c.w → x ≠ y → Near G x y c.J →
      5*C.P.θ < 1/24 → ((c.w:ℝ)+1)*(400*c.L*C.P.θ) ≤ G.dist x y →
      c.calls*C.P.η ≤ 1/(2:ℝ)^(20*h) →
      Meets (s.run C G x y h) (fun z => ∃ ab, z = some ab ∧ Balanced G x y c.w ab)
        (h*((tape s:ℝ)+c.calls*A)) (2/(2:ℝ)^h)

theorem Station.works [NeZero c.n] (s : c.Station) (hh : 8 ≤ h)
    (hn : c.n ≤ 2^h) (hw : c.w+1 ≤ 2^h) (hl : 2*c.cap ≤ 2^h) (ht : c.T = 32*h)
    (hs : tape s ≤ bitsBound c.w h) : Works s h := by
  refine ⟨hs,?_⟩
  intro C G x y
  obtain ⟨hb,hk⟩ := s.runs C G x y h
  refine ⟨hb,hk,?_⟩
  intro A ha hr hne hd hθ hv hη
  obtain ⟨he,hz⟩ := accurate_of_le hh hn hw hl ht C.P.η hη
  exact (s.meets ha hr hne hd hθ hv he h).weaken (fun _ z => z) le_rfl
    ((add_le_add (mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg _)) le_rfl).trans
      (amplified (by omega)))

/-- Public b-bit input bounds and a binary distance scale suffice.
This is existence in the paid model; it does not compile field
arithmetic or coherent mask evaluation. -/
theorem grid_boundaries {n w J b : ℕ} [NeZero n] (hn : n ≤ 2^b)
    (hw : w+1 ≤ 2^b) (hj : J ≤ 2^b) (hb : BinaryHeight J) :
    ∃ s : (grid n w J b).Station, Works s (bits b) := by
  obtain ⟨s⟩ := (grid_fit hw hj hb n).station
  exact ⟨s,s.works (by unfold bits; omega) (grid_input hn) (grid_input hw)
    ((Nat.mul_le_mul_right _ (by decide : 2 ≤ 64)).trans (grid_size hw _ _))
    rfl (grid_tape hw hn s)⟩

end PathPrinting.Blocks.Thin.Grid
