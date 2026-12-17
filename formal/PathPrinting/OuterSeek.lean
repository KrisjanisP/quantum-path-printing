module

public import PathPrinting.OuterScale

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Outer
open Kruskal Electrical SimpleGraph Locality Balls Paid Inspection Portal Thin.Grid

variable {n w b : ℕ} {G : SimpleGraph (Fin n)} {s t : Fin n} {p : G.Walk s t}
    {P : Settings} {d : Fin n → ℕ} {D σ γ : ℝ} {f : Span p.length → Fin n → ℝ}

theorem distinct (h : World p P d D σ γ f) (I : Span p.length) :
    p.getVert I.left ≠ p.getVert I.right :=
  (dist_ne_zero_iff_ne_and_reachable.mp ((h.length I).trans_ne I.pos.ne')).1

def unitPrice (P : Settings) (D : ℝ) := Locality.rate P.bits P.shots D P.θ

theorem unit_nonneg (P : Settings) (D : ℝ) : 0 ≤ unitPrice P D := by
  unfold unitPrice Locality.rate
  positivity

/-- Accuracy and cost are needed only at heights no larger than four
times the distance. The stopping index is itself a random observation. -/
theorem gauge_meets (h : World p P d D σ γ f) (hw : Bounded (core G s t) w)
    (hn : 32*(w+1)*n ≤ 2^b) (hD : 4 ≤ D) (I : Span p.length) :
    Meets (gauge P d G (p.getVert I.left) (p.getVert I.right) b)
      (ScaleAt G (p.getVert I.left) (p.getVert I.right) w b)
      (((b:ℝ)+1)*(unitPrice P D*loadAt d f I)) (((b:ℝ)+1)*P.batchRisk) := by
  let x := p.getVert I.left
  let y := p.getVert I.right
  obtain ⟨q,hq,hl⟩ := GraphFlow.segment_exists p I.lt.le I.bound
  have hp := q.isPath_of_length_eq_dist (length_eq_dist_of_subwalk h.shortest hq)
  obtain ⟨r,hr,h₁,h₂⟩ := (h.rank hw I).distance le_rfl ⟨q,hp,q.start_mem_support⟩
    ⟨q,hp,q.end_mem_support⟩ (distinct h I) q.reachable
  rw [h.length I] at h₁ h₂
  have hm : max 1 r ≤ I.len := max_le (by exact_mod_cast I.pos) h₁
  have hlen : I.len ≤ n := hl.symm.trans_le (by simpa using hp.length_lt.le : q.length ≤ n)
  have hc : 2*max 1 r ≤ (2:ℝ)^b := by
    refine (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    exact_mod_cast (Nat.mul_le_mul (by omega : 2 ≤ 32*(w+1)) hlen).trans hn
  have read (j : ℕ) (hj : (2:ℝ)^j ≤ 4*max 1 r) :
      Meets ((P.calibrate G d x y (2^j)).send Prod.snd)
        (GraphFlow.Accurate G x y ((2:ℝ)^j) (2*P.θ))
        (unitPrice P D*loadAt d f I) P.batchRisk := by
    have hu : ((2^j:ℕ):ℝ) ≤ D*I.len := by
      push_cast
      exact hj.trans (mul_le_mul hD hm (by positivity) (by linarith))
    have hr' := tune_report h.precise h.capacity h.profile I h.wide h.pos
      (by linarith [h.pos,h.small]) (Nat.one_le_pow _ _ (by decide)) hu (h.left I) (h.right I) h.room
    apply hr'.send
    intro z hz
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using hz.2
  have ht := unit_nonneg P D
  have hl' : 0 ≤ loadAt d f I := zero_le_one.trans (h.load_ge I)
  exact (seek_spec hr (by linarith [h.fine,h.precise.pos]) (by positivity)
    (batch_nonneg h.precise) hc read).weaken
    (fun _ hi => scale_of_interval h I hn h₁ h₂ hi) le_rfl le_rfl

theorem gauge_runs (P : Settings) (d : Fin n → ℕ) (G : SimpleGraph (Fin n))
    (x y : Fin n) (b : ℕ) :
    Builds (Shot G d) (gauge P d G x y b) ∧ Bound (gauge P d G x y b) ((b+1)*ceiling P) := by
  let read := fun j : ℕ => (P.calibrate G d x y (2^j)).send Prod.snd
  have hard (k j : ℕ) : Bound (seek read k j) (k*ceiling P) := by
    induction k generalizing j with
    | zero => exact ret_bound _ _
    | succ k ih =>
      rw [seek,Nat.succ_mul,Nat.add_comm (k*ceiling P)]
      apply ((calibration_bound P G d x y (2^j)).send Prod.snd).seq
      intro r
      split
      · exact ret_bound _ _
      · exact ih _
  exact ⟨Builds.seek (read := read) (fun j => (Shot.calibrate P G d x y j).send _) _ _,hard _ _⟩

end PathPrinting.Blocks.Outer
