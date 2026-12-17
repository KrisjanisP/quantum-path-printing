module

public import PathPrinting.BallRadii

@[expose] public section
noncomputable section
namespace PathPrinting.Balls
open SimpleGraph GraphFlow
open scoped GraphFlow

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {s t x y z u : V}
  {p : G.Walk s t} {b A i j k : ℕ} {α γ H J ε : ℝ} {c : V → ℝ}

/-- Values available to the selection rule for one occurrence. `clear`
means the bounded exploration finished and found neither terminal. -/
structure Check (V : Type*) where
  center : V
  clear : Bool
  left : ℝ
  right : ℝ
  score : ℝ

def Check.keep (t : Check V) (γ : ℝ) :=
  t.clear = true ∧ t.left ≤ 1/(1+2*fraction γ) ∧ t.right ≤ 1/(1+2*fraction γ)

/-- Only ask for a score on a retained occurrence, and only require
accurate balance tests within the calibrated ball. -/
structure Check.Sound (q : Check V) (G : SimpleGraph V) (x y : V)
    (b A : ℕ) (γ H J ε : ℝ) (c : V → ℝ) (e : G.edgeSet) : Prop where
  endpoint : q.center ∈ e.val
  tested : q.clear = true →
    (vertices G q.center (4*boundaryRadius b)).card ≤ A ∧
    ¬ near G x (4*boundaryRadius b) q.center ∧ ¬ near G y (4*boundaryRadius b) q.center
  complete : (vertices G q.center (4*boundaryRadius b)).card ≤ A →
    (∀ a, near G q.center (4*boundaryRadius b) a → c a ≤ J^2) →
    ¬ near G x (4*boundaryRadius b) q.center → ¬ near G y (4*boundaryRadius b) q.center →
    q.clear = true
  balance : q.clear = true → ClockReuse.Ball G x q.center (16*H) →
    Accurate G x q.center H ε q.left ∧ Accurate G y q.center H ε q.right
  deletion : q.keep γ → Accurate (remove G q.center (coreRadius b)) x y H ε q.score

structure Tolerance (α γ ε : ℝ) : Prop where
  balance : ε ≤ fraction γ/8
  score : ε ≤ α*γ/10000
  draw : ε ≤ γ^2/10000

def Room (G : SimpleGraph V) (x : V) (c : V → ℝ) (H J : ℝ) :=
  ∀ a, ClockReuse.Ball G x a (16*H) → c a ≤ J^2

theorem room_of_plus (hc : ∀ a, 0 ≤ c a) (hH : 1 ≤ H) (hJ : 2 ≤ J)
    {θ : ℝ} (hθ : θ ≤ 1/100) {f : V → ℝ}
    (hf : ClockReuse.plus G c x y (16*H) J f ≤ θ) : Room G x c H J := by
  have hp : 0 < 16*H := by linarith
  obtain ⟨q,_,_,hb,_,_,hm,_⟩ := ClockReuse.reuse G c x y (16*H) J θ f hp hJ hc hθ hf
  intro a ha
  have h : c a*(q a)^2 ≤ OnePin.normSq c q :=
    Finset.single_le_sum (f := fun v => c v*(q v)^2)
      (fun v _ => mul_nonneg (hc v) (sq_nonneg _)) (Finset.mem_univ a)
  rw [hb a ha,one_pow,mul_one] at h
  refine (h.trans hm).trans ((div_le_iff₀ hp).mpr ?_)
  linarith [mul_le_mul_of_nonneg_right (show 16*θ ≤ 16*H by linarith) (sq_nonneg J)]

namespace Window
variable (W : Window p b A α i j x y) (S : Scale γ ((j-i : ℕ):ℝ) H)
  (tol : Tolerance α γ ε) {q : Check V} {e : G.edgeSet}
  (hs : q.Sound G x y b A γ H J ε c e)
include W S

theorem middle_sides (hu : γ ≤ threshold b A α)
    (hk : Middle i j k) (hz : near G (p.getVert k) (b+1) z) :
    ¬ near G x (4*boundaryRadius b) z ∧ ¬ near G y (4*boundaryRadius b) z ∧
    ResistanceGE G x z (4*fraction γ*H) ∧ ResistanceGE G y z (4*fraction γ*H) := by
  obtain ⟨hl,hr,hl',hr'⟩ := W.segment_bounds hk
  have hz' := hz.mono (show b+1 ≤ boundaryRadius b by unfold boundaryRadius; omega)
  obtain ⟨hik,hkj,hm,hm'⟩ := hk
  have hk' := hkj.trans W.right
  have hx' : ¬ near G x (4*boundaryRadius b) z := by
    intro h
    have h' := (W.leftNear.trans (h.trans hz.symm)).2
    obtain ⟨w,hw,hw'⟩ := segment_exists p hik hk'
    have hd := length_eq_dist_of_subwalk W.promise.shortest hw
    omega
  have hy' : ¬ near G y (4*boundaryRadius b) z := by
    intro h
    have h' := (hz.trans (h.symm.trans W.rightNear.symm)).2
    obtain ⟨w,hw,hw'⟩ := segment_exists p hkj W.right
    have hd := length_eq_dist_of_subwalk W.promise.shortest hw
    omega
  have hbound := (S.parameters W.length_pos).2.2
  have aux {a d : V} {m : ℕ} (hm : j-i ≤ 3*m)
      (hr : ∃ r, IsResistance G a d r ∧ γ*(m:ℝ) ≤ r ∧ r ≤ (1+α/4)*m) :
      ResistanceGE G a d (4*fraction γ*H) := by
    obtain ⟨r,⟨_,⟨f,hf,he⟩,_⟩,hr,_⟩ := hr
    have h : ((j-i : ℕ):ℝ) ≤ 3*m := by exact_mod_cast hm
    have ht : 4*fraction γ*H ≤ r := by
      linarith [mul_le_mul_of_nonneg_left h S.pos.le]
    exact ⟨f,hf,(mul_le_mul_of_nonneg_right ht (PathEnergy.energy_nonneg _ _)).trans he⟩
  exact ⟨hx',hy',aux hm (W.promise.representatives hk' hl W.leftNear hz' hu),
    resistance_symm.mp (aux hm' (W.promise.representatives W.right hr hz' W.rightNear hu))⟩

include tol hs

theorem hit_kept (hu : γ ≤ threshold b A α) (hc : Room G x c H J)
    (he : e ∈ middleEdges p b i j) :
    q.keep γ ∧ ResistanceGE (remove G q.center (coreRadius b)) x y ((1+α/2)*↑(j-i : ℕ)) := by
  obtain ⟨k,hk,h⟩ := (mem_middleEdges _).mp he
  have hz := endpoint_near h hs.endpoint
  obtain ⟨hcard,hclock⟩ := W.clock_middle hk hz S.lower
  obtain ⟨hx,hy,hl,hr⟩ := W.middle_sides S hu hk hz
  have ht := hs.complete hcard (fun a ha => hc _ (hclock a ha)) hx hy
  obtain ⟨ha,hb⟩ := hs.balance ht (hclock _ ⟨.rfl,by simp⟩)
  obtain ⟨hp,hq,_⟩ := S.parameters W.length_pos
  have hH := W.length_pos.trans_le S.lower
  refine ⟨⟨ht,pass_of_large hH hp hq tol.balance hl ha,
    pass_of_large hH hp hq tol.balance hr hb⟩,?_⟩
  have hα := W.promise.pos
  have hd := W.length_pos
  have hlong := W.long
  apply larger_ball (by positivity)
    (W.promise.local_ball W.right (by omega) W.leftNear W.rightNear hk).2.2
  exact fun a h => (hz.symm.trans h).mono (by unfold coreRadius; omega)

theorem retained_far (hq : q.keep γ) :
    Far G x q.center (boundaryRadius b) (fraction γ*H) ∧
    Far G y q.center (boundaryRadius b) (fraction γ*H) := by
  obtain ⟨_,hx,hy⟩ := hs.tested hq.1
  have hH := W.length_pos.trans_le S.lower
  obtain ⟨hp,hu,_⟩ := S.parameters W.length_pos
  refine ⟨far_of_pass hH hp hu tol.balance hx hq.2.1 ?_,
    far_of_pass hH hp hu tol.balance hy hq.2.2 ?_⟩
  · intro hb
    obtain ⟨hr,hd⟩ := clockBall_iff.mp hb
    exact (hs.balance hq.1 (clockBall_iff.mpr ⟨hr,by nlinarith⟩)).1
  · intro hb
    obtain ⟨hr,hd⟩ := clockBall_iff.mp hb
    obtain ⟨hxy,hxy'⟩ := W.clock_end S.lower
    have ht : (G.dist x q.center:ℝ) ≤ G.dist x y + (G.dist y q.center:ℝ) := by
      exact_mod_cast hxy.dist_triangle_left q.center
    exact (hs.balance hq.1 (clockBall_iff.mpr ⟨hxy.trans hr,by nlinarith⟩)).2

end Window

variable {ω : ℕ → Option G.edgeSet} {q : ℕ → Check V} {n : ℕ}

def kept (ω : ℕ → Option G.edgeSet) (q : ℕ → Check V) (γ : ℝ) (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range n).filter fun a => ω a ≠ none ∧ (q a).keep γ

omit [Fintype V] in
theorem mem_kept {a : ℕ} :
    a ∈ kept ω q γ n ↔ a < n ∧ ω a ≠ none ∧ (q a).keep γ := by
  classical
  simp [kept]

def Wins (ω : ℕ → Option G.edgeSet) (q : ℕ → Check V) (γ : ℝ) (n m : ℕ) :=
  m ∈ kept ω q γ n ∧ ∀ a ∈ kept ω q γ n, (q m).score ≤ (q a).score

/-- The winner can differ from the good draw. Every minimum, including
ties and repeated draws of the same edge, certifies a valid split. -/
theorem Window.choose (W : Window p b A α i j x y) (S : Scale γ ((j-i : ℕ):ℝ) H)
    (hu : γ ≤ threshold b A α) (tol : Tolerance α γ ε) (hc : Room G x c H J)
    (hs : ∀ a < n, ∀ e, ω a = some e → (q a).Sound G x y b A γ H J ε c e)
    (hh : ∃ a < n, ω a ∈ some '' (↑(middleEdges p b i j) : Set G.edgeSet)) :
    (∃ m, Wins ω q γ n m) ∧
    ∀ m, Wins ω q γ n m → Divider p b A i j (fraction γ) (vertices G (q m).center (coreRadius b)) := by
  classical
  obtain ⟨a,ha,e,he,he'⟩ := hh
  have hs' := hs a ha e he'.symm
  obtain ⟨hk,hd⟩ := W.hit_kept S tol hs' hu hc he
  have ha' : a ∈ kept ω q γ n := mem_kept.mpr ⟨ha,by rw [← he']; simp,hk⟩
  refine ⟨Finset.exists_min_image _ (fun m => (q m).score) ⟨a,ha'⟩,?_⟩
  intro m hm
  obtain ⟨hmn,hn,hq⟩ := mem_kept.mp hm.1
  obtain ⟨e',he''⟩ := Option.ne_none_iff_exists'.mp hn
  have ht := hs m hmn e' he''
  obtain ⟨hx,hy⟩ := W.retained_far S tol ht hq
  obtain ⟨L,hL,hb⟩ := short_block W.promise.pos W.promise.small S.pos W.length_pos
    S.lower S.upper tol.score hd (hs'.deletion hk) (ht.deletion hq) (hm.2 a ha')
  have hl := W.long
  exact divider_of_block W.promise.shortest (by omega) W.right W.leftNear W.rightNear hx hy
    (S.parameters W.length_pos).1.le S.lower (ht.tested hq.1).1 (W.margin.trans hL) hb

end PathPrinting.Balls
