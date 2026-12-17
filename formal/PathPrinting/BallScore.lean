module

public import PathPrinting.BallCrossing
public import PathPrinting.BallGaps
public import PathPrinting.TreeCurrent

@[expose] public section
noncomputable section
namespace PathPrinting
open SimpleGraph GraphFlow
open scoped GraphFlow

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {x y z : V}
  {H ε a b R : ℝ}

namespace GraphFlow

/-- Accuracy for one resistance reading. Infinite resistance has signal
zero. The algorithms use this condition only on distinct endpoints. -/
def Accurate (G : SimpleGraph V) (x y : V) (H ε a : ℝ) :=
  (∀ R, IsResistance G x y R → |a-H/(H+R)| ≤ ε) ∧
  (¬ G.Reachable x y → |a| ≤ ε)

theorem resistance_le_dist (hxy : x ≠ y) (hr : G.Reachable x y) :
    ∃ r, IsResistance G x y r ∧ r ≤ (G.dist x y : ℝ) := by
  obtain ⟨N,hN⟩ := exists_orientation G
  obtain ⟨w,hw,hl⟩ := hr.exists_path_of_dist
  obtain ⟨f,hf,he⟩ := exists_electric_le_path G N hN w hw
  rw [hl] at he
  exact ⟨_,electric_resistance N hN hxy hf,he⟩

theorem ResistanceGE.distinct (h : ResistanceGE G x y R) : x ≠ y := by
  rintro rfl
  obtain ⟨_,he,_⟩ := h
  simp at he

theorem resistanceGE_unreachable (h : ¬ G.Reachable x y) (hR : 0 < R) :
    ResistanceGE G x y R := by
  obtain ⟨N,hN⟩ := exists_orientation G
  have hxy : x ≠ y := fun he => h (he ▸ Reachable.rfl)
  exact (resistanceGE_iff G N hN hxy hR).mpr fun f hf =>
    (h ((unitFlow_iff_reachable G N hN x y).mp ⟨f,hf⟩)).elim

theorem Accurate.upper (h : Accurate G x y H ε a) (hH : 0 < H)
    (hr : 0 < R) (hd : ResistanceGE G x y R) : a ≤ H/(H+R) + ε := by
  by_cases hc : G.Reachable x y
  · obtain ⟨r,hR,_⟩ := resistance_le_dist hd.distinct hc
    have hb := div_le_div_of_nonneg_left hH.le (by positivity : 0 < H+R)
      (add_le_add_right (hR.2.2 _ hd) H)
    linarith [(abs_le.mp (h.1 r hR)).2]
  · linarith [(abs_le.mp (h.2 hc)).2,show 0 < H/(H+R) by positivity]

theorem Accurate.strict (h : Accurate G x y H ε a) (hH : 0 < H)
    (hxy : x ≠ y) (hr : 0 < R) (ha : a+ε < H/(H+R)) :
    ∃ L, R < L ∧ ResistanceGE G x y L := by
  by_cases hc : G.Reachable x y
  · obtain ⟨r,hR,_⟩ := resistance_le_dist hxy hc
    refine ⟨r,?_,hR.2.1⟩
    by_contra! hle
    have hb := div_le_div_of_nonneg_left hH.le (add_pos hH hR.1) (add_le_add_right hle H)
    linarith [(abs_le.mp (h.1 r hR)).1]
  · exact ⟨R+1,by linarith,resistanceGE_unreachable hc (by positivity)⟩

end GraphFlow

namespace Balls

variable {α γ d l : ℝ} {T : ℕ}

omit [Fintype V] in
theorem clockBall_iff :
    ClockReuse.Ball G x z H ↔ G.Reachable x z ∧ (G.dist x z:ℝ) ≤ H := by
  constructor
  · rintro ⟨w,_,hw⟩
    exact ⟨w.reachable,(Nat.cast_le.mpr (SimpleGraph.dist_le w)).trans hw⟩
  · rintro ⟨h,hh⟩
    obtain ⟨w,hw,hl⟩ := h.exists_path_of_dist
    exact ⟨w,hw,by rwa [hl]⟩

theorem far_of_pass (hH : 0 < H) (hl : 0 < l) (hu : l ≤ 1/4) (he : ε ≤ l/8)
    (hd : ¬ near G x (4*T) z) (hp : a ≤ 1/(1+2*l))
    (ha : ClockReuse.Ball G x z (l*H) → Accurate G x z H ε a) :
    Far G x z T (l*H) := by
  refine ⟨hd,?_⟩
  intro hr
  by_contra! hle
  have hne : x ≠ z := by
    rintro rfl
    exact hd ⟨.rfl,by simp⟩
  obtain ⟨r,hR,hb⟩ := resistance_le_dist hne hr
  have ht := (abs_le.mp ((ha (clockBall_iff.mpr ⟨hr,hle⟩)).1 r hR)).1
  have hq : 1/(1+l) ≤ H/(H+r) := by
    apply (div_le_div_iff₀ (by positivity) (add_pos hH hR.1)).mpr
    linarith
  linarith [(signal_gaps hl hu).1]

theorem pass_of_large (hH : 0 < H) (hl : 0 < l) (hu : l ≤ 1/4) (he : ε ≤ l/8)
    (hd : ResistanceGE G x z (4*l*H)) (ha : Accurate G x z H ε a) :
    a ≤ 1/(1+2*l) := by
  have h := ha.upper hH (by positivity) hd
  have heq : H/(H+4*l*H) = 1/(1+4*l) := by field_simp
  linarith [(signal_gaps hl hu).2]

/-- Compare two *estimates*. The better deletion can disconnect the
terminals; no finite resistance is assumed for either candidate. -/
theorem short_block {D E : SimpleGraph V}
    (ha : 0 < α) (ha' : α ≤ 1) (hg : 0 < γ) (hd : 0 < d)
    (hh : d ≤ H) (hu : H ≤ 32*d/γ) (he : ε ≤ α*γ/10000)
    (hgood : ResistanceGE D x y ((1+α/2)*d))
    (had : Accurate D x y H ε a) (hbe : Accurate E x y H ε b) (hmin : b ≤ a) :
    ∃ L, (1+α/4)*d < L ∧ ResistanceGE E x y L := by
  have hH := hd.trans_le hh
  obtain ⟨hl,hr⟩ := score_gap ha ha' hg hd hh hu
  apply hbe.strict hH hgood.distinct (by positivity)
  linarith [had.upper hH (by positivity) hgood,mul_pos ha hg]

theorem larger_ball {u : V} {i j : ℕ} (hr : 0 < R)
    (h : ResistanceGE (remove G x i) y z R)
    (hsub : ∀ a, near G x i a → near G u j a) :
    ResistanceGE (remove G u j) y z R := by
  obtain ⟨N,hN⟩ := exists_orientation G
  apply (resistanceGE_delete_finset_iff G N hN h.distinct hr (incident G u j)).mpr
  intro f hf hz
  apply (resistanceGE_delete_finset_iff G N hN h.distinct hr (incident G x i)).mp h f hf
  intro e he
  obtain ⟨a,ha,ha'⟩ := (mem_incident _ _ _ _).mp he
  exact hz e ((mem_incident _ _ _ _).mpr ⟨a,ha,hsub a ha'⟩)

end Balls
end PathPrinting
