module

public import PathPrinting.BallBudget
public import PathPrinting.Decay

@[expose] public section
noncomputable section
namespace PathPrinting.Balls
open Locality SimpleGraph

variable {V : Type} {G : SimpleGraph V} {s t x y : V} {p : G.Walk s t}
  {b A d k n : ℕ} {η : ℝ} {I : Span d}

/-- A public depth bound, depending on a length cap rather than the
unreported distance. -/
def depth (η : ℝ) (N : ℕ) := Confidence.repeats (η/2) (1/((N:ℝ)+1))

def Enough (η : ℝ) (I : Span d) (n : ℕ) :=
  (1-η/2)^n * (I.len:ℝ) < 1

theorem depth_enough (hη : 0 < η) (hu : η ≤ 1) {N : ℕ} (hN : d ≤ N) :
    Enough η I (depth η N) := by
  have hl : (I.len:ℝ) ≤ N := by
    exact_mod_cast (Nat.sub_le _ _).trans (I.bound.trans hN)
  have h := Confidence.decay (by linarith : 0 < η/2) (by linarith)
    (by positivity : 0 < 1/((N:ℝ)+1)) (le_refl (depth η N))
  apply lt_of_le_of_lt (mul_le_mul h hl (by positivity) (by positivity))
  rw [div_mul_eq_mul_div]
  exact (div_lt_iff₀ (by positivity)).mpr (by linarith)

theorem Enough.ne_zero (h : Enough η I n) : n ≠ 0 := by
  rintro rfl
  have hp : (1:ℝ) ≤ I.len := by exact_mod_cast I.pos
  simp [Enough,hp.not_gt] at h

structure SplitAt (η : ℝ) (I : Span d) (k : ℕ) : Prop where
  left : I.left < k
  right : k < I.right
  leftGap : η*I.len/2 ≤ ((k-I.left:ℕ):ℝ)
  rightGap : η*I.len/2 ≤ ((I.right-k:ℕ):ℝ)

def SplitAt.first (h : SplitAt η I k) : Span d :=
  ⟨I.left,k,h.left,h.right.le.trans I.bound⟩

def SplitAt.last (h : SplitAt η I k) : Span d :=
  ⟨k,I.right,h.right,I.bound⟩

theorem SplitAt.sum (h : SplitAt η I k) : h.first.len + h.last.len = I.len := by
  have := h.left
  have := h.right
  simp only [Span.len,first,last]
  omega

theorem SplitAt.children (h : SplitAt η I k) (hu : η ≤ 1) (hf : Enough η I (n+1)) :
    Enough η h.first n ∧ Enough η h.last n := by
  have hsum : (h.first.len:ℝ) + h.last.len = I.len := by exact_mod_cast h.sum
  have hl : η*I.len/2 ≤ (h.first.len:ℝ) := h.leftGap
  have hr : η*I.len/2 ≤ (h.last.len:ℝ) := h.rightGap
  have hstep (J : Span d) (hc : (J.len:ℝ) ≤ (1-η/2)*I.len) : Enough η J n := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hc
      (pow_nonneg (by linarith : 0 ≤ 1-η/2) n))
    rw [← mul_assoc,← pow_succ]
    exact hf
  exact ⟨hstep _ (by linarith),hstep _ (by linarith)⟩

structure Boundary (p : G.Walk s t) (b A i : ℕ) (X : Finset V) : Prop where
  inhabited : X.Nonempty
  size : X.card ≤ A
  close : ∀ x ∈ X, near G (p.getVert i) (boundaryRadius b) x

theorem singleton {i : ℕ} (hA : 0 < A)
    (h : near G (p.getVert i) (boundaryRadius b) x) :
    Boundary p b A i {x} := by
  exact ⟨Finset.singleton_nonempty _,by rw [Finset.card_singleton]; exact hA,by simpa using h⟩

theorem Divider.split {Z : Finset V} {I : Span p.length}
    (h : Divider p b A I.left I.right η Z) :
    ∃ k, SplitAt η I k ∧ Boundary p b A k Z := by
  obtain ⟨k,hl,hr,ha,hb,hc⟩ := h.position
  exact ⟨k,⟨hl,hr,ha,hb⟩,h.nonempty,h.card,hc⟩

end PathPrinting.Balls
