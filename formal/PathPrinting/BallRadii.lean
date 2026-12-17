module

public import PathPrinting.BallScore

@[expose] public section
noncomputable section
namespace PathPrinting.Balls
open SimpleGraph GraphFlow
open scoped GraphFlow

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {s t x y z u v : V}
  {p : G.Walk s t} {b A i j k : ℕ} {α β γ H : ℝ}

/-- The volume promise uses the original parameter even if search uses
a lower dyadic approximation within a factor two. -/
theorem search_radius (hb : 1 ≤ b) (ha : 0 < α) (ha' : α ≤ 1) (hβ : α ≤ 2*β) :
    4*minimumLength b β+7*boundaryRadius b ≤ volumeRadius b α := by
  have hp : 0 < β := by linarith
  have hg : (gapSize b : ℝ)+boundaryRadius b ≤ 11*b := by
    exact_mod_cast (show gapSize b+boundaryRadius b ≤ 11*b by
      unfold gapSize boundaryRadius; omega)
  have ht : (boundaryRadius b : ℝ) ≤ 6*b := by
    exact_mod_cast (show boundaryRadius b ≤ 6*b by unfold boundaryRadius; omega)
  have h1 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hh : 100*((gapSize b:ℝ)+boundaryRadius b)/β ≤ 2200*b/α := by
    apply (div_le_div_iff₀ hp ha).mpr
    nlinarith [mul_le_mul_of_nonneg_right hg ha.le,
      mul_le_mul_of_nonneg_right hβ (Nat.cast_nonneg (α := ℝ) b)]
  have hc : (minimumLength b β : ℝ) < 2200*b/α+1 :=
    (Nat.ceil_lt_add_one (by positivity)).trans_le (add_le_add_left hh _)
  apply Nat.cast_le (α := ℝ) |>.mp
  apply le_trans _ (Nat.le_ceil _)
  push_cast
  apply (le_div_iff₀ ha).mpr
  have hm := (lt_div_iff₀ ha).mp (show (minimumLength b β:ℝ)-1 < 2200*b/α by linarith)
  linarith [mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) (boundaryRadius b)) ha']

theorem Promise.base (P : Promise p b A α) (hi : i ≤ p.length)
    (hx : near G (p.getVert i) (boundaryRadius b) x)
    (hy : near G (p.getVert j) (boundaryRadius b) y)
    (hβ : α ≤ 2*β) :
    let m := minimumLength b β
    let T := boundaryRadius b
    (vertices G x (4*m+2*T)).card ≤ A ∧
      (∀ u, near G (p.getVert i) T u → (vertices G u (4*m+6*T)).card ≤ A) ∧
      (near G x (4*m+2*T) y →
        ∀ u v, near G (p.getVert i) T u → near G (p.getVert j) T v →
          near G u (4*m+6*T) v) := by
  intro m T
  have hcard := P.volume_le hi (search_radius P.radius P.pos P.small hβ)
  have hbound (a : V) (ha : near G (p.getVert i) T a) (r : ℕ) (hr : r ≤ 4*m+6*T) :
      (vertices G a r).card ≤ A := by
    refine (Finset.card_le_card ?_).trans hcard
    intro w hw
    exact (mem_vertices _ _ _ _).mpr
      ((ha.trans ((mem_vertices _ _ _ _).mp hw)).mono (by unfold T m at *; omega))
  refine ⟨hbound x hx _ (by omega),fun u hu => hbound u hu _ le_rfl,?_⟩
  intro hxy u v hu hv
  exact (((hu.symm.trans hx).trans hxy).trans (hy.symm.trans hv)).mono (by unfold T; omega)

/-- The non-base branch, with the original witnesses kept out of the
selection rule. The scale assumptions are recorded separately. -/
structure Window (p : G.Walk s t) (b A : ℕ) (α : ℝ) (i j : ℕ) (x y : V) : Prop where
  promise : Promise p b A α
  right : j ≤ p.length
  long : 4*minimumLength b α < j-i
  leftNear : near G (p.getVert i) (boundaryRadius b) x
  rightNear : near G (p.getVert j) (boundaryRadius b) y

theorem Promise.window (P : Promise p b A α) (hij : i ≤ j) (hj : j ≤ p.length)
    (hx : near G (p.getVert i) (boundaryRadius b) x)
    (hy : near G (p.getVert j) (boundaryRadius b) y)
    (h : ¬ near G x (4*minimumLength b α+2*boundaryRadius b) y) :
    Window p b A α i j x y := by
  refine ⟨P,hj,?_,hx,hy⟩
  exact lt_of_not_ge fun hn => h ((interval_distance P.shortest hij hj hx hy).1.mono (by omega))

def fraction (γ : ℝ) := γ^2/4096

structure Scale (γ d H : ℝ) : Prop where
  pos : 0 < γ
  small : γ ≤ 1
  lower : d ≤ H
  upper : H ≤ 32*d/γ

theorem Scale.parameters {d : ℝ} (S : Scale γ d H) (hd : 0 < d) :
    0 < fraction γ ∧ fraction γ ≤ 1/4 ∧ 4*fraction γ*H < γ*d/3 := by
  have hg := S.pos
  have hu := (le_div_iff₀ hg).mp S.upper
  unfold fraction
  exact ⟨by positivity,by nlinarith [S.small],by
    linarith [mul_le_mul_of_nonneg_left hu hg.le, mul_pos hg hd]⟩

namespace Window
variable (W : Window p b A α i j x y)
include W

theorem length_pos : 0 < ((j-i : ℕ):ℝ) := by
  exact_mod_cast (Nat.zero_le _).trans_lt W.long

theorem margin :
    ((j-i : ℕ):ℝ)+6*boundaryRadius b < (1+α/4)*((j-i : ℕ):ℝ) := by
  have h := (long_bounds W.promise.pos W.promise.small (le_refl (minimumLength b α))).2.2
  have hl : 4*(minimumLength b α:ℝ) < ↑(j-i : ℕ) := by exact_mod_cast W.long
  linarith [mul_lt_mul_of_pos_left hl W.promise.pos,Nat.cast_nonneg (α := ℝ) (boundaryRadius b)]

theorem segment_bounds (hk : Middle i j k) :
    minimumLength b α ≤ k-i ∧ minimumLength b α ≤ j-k ∧
    5*boundaryRadius b+b+1 < k-i ∧ 5*boundaryRadius b+b+1 < j-k := by
  obtain ⟨_,_,hl,hr⟩ := hk
  have h := (long_bounds W.promise.pos W.promise.small (le_refl (minimumLength b α))).1
  have hd := W.long
  unfold boundaryRadius gapSize at *
  omega

theorem scale (hg : 0 < γ) (hu : γ ≤ threshold b A α)
    {h r : ℝ} (hr : IsResistance G x y r)
    (hl : max 1 r/2 ≤ h) (hh : h ≤ 4*max 1 r) :
    Scale γ ((j-i : ℕ):ℝ) (4*h/γ) := by
  have hlong := W.long
  obtain ⟨R,hR,hlow,hhigh⟩ := W.promise.representatives W.right (by omega)
    W.leftNear W.rightNear hu
  have he := le_antisymm (hr.2.2 _ hR.2.1) (hR.2.2 _ hr.2.1)
  subst R
  have hd : (1:ℝ) ≤ ↑(j-i : ℕ) := by exact_mod_cast (show 1 ≤ j-i by omega)
  have hm : max 1 r ≤ 2*↑(j-i : ℕ) := max_le (by linarith) (by nlinarith [W.promise.small])
  refine ⟨hg,hu.trans (threshold_bounds W.promise.pos W.promise.small
    (W.promise.radius.trans W.promise.bound) b).2,?_,?_⟩
  · apply (le_div_iff₀ hg).mpr
    linarith [le_max_right (1:ℝ) r,hr.1]
  · exact div_le_div_of_nonneg_right (by linarith) hg.le

theorem clock_end (hH : ((j-i : ℕ):ℝ) ≤ H) :
    G.Reachable x y ∧ (G.dist x y : ℝ) ≤ 2*H := by
  have hl := W.long
  have h := (long_bounds W.promise.pos W.promise.small (le_refl (minimumLength b α))).2.1
  obtain ⟨_,hr,hd⟩ := W.promise.separated W.right (by omega) W.leftNear W.rightNear
  exact ⟨hr,le_trans (by exact_mod_cast (show G.dist x y ≤ 2*(j-i) by omega))
    (mul_le_mul_of_nonneg_left hH (by norm_num))⟩

theorem clock_middle (hk : Middle i j k) (hz : near G (p.getVert k) (b+1) z)
    (hH : ((j-i : ℕ):ℝ) ≤ H) :
    (vertices G z (4*boundaryRadius b)).card ≤ A ∧
      ∀ a, near G z (4*boundaryRadius b) a → ClockReuse.Ball G x a (16*H) := by
  have ht := (W.segment_bounds hk).2.2.1
  obtain ⟨hik,hkj,_,_⟩ := hk
  have hm := (long_bounds W.promise.pos W.promise.small (le_refl (minimumLength b α))).2.1
  constructor
  · have hc := W.promise.volume_le (hkj.trans W.right)
      (search_radius W.promise.radius W.promise.pos W.promise.small (by linarith [W.promise.pos] : α ≤ 2*α))
    refine (Finset.card_le_card ?_).trans hc
    intro a ha
    exact (mem_vertices _ _ _ _).mpr ((hz.trans ((mem_vertices _ _ _ _).mp ha)).mono (by omega))
  · intro a ha
    obtain ⟨w,_,hw⟩ := segment_exists p hik (hkj.trans W.right)
    have hn : near G (p.getVert i) (k-i) (p.getVert k) :=
      ⟨w.reachable,(SimpleGraph.dist_le w).trans_eq hw⟩
    have h := (W.leftNear.symm.trans hn).trans (hz.trans ha)
    refine clockBall_iff.mpr ⟨h.1,le_trans ?_ (mul_le_mul_of_nonneg_left hH (by norm_num))⟩
    exact_mod_cast (show G.dist x a ≤ 16*(j-i) by have := h.2; omega)

end Window
end PathPrinting.Balls
