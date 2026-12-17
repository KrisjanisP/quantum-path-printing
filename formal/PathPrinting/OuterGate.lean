module

public import PathPrinting.OuterGrid

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Outer
open Kruskal Electrical SimpleGraph Locality Balls Paid Inspection Portal Thin.Grid

variable {n w b U : ℕ} [NeZero n] {D σ γ : ℝ} {P : Settings}
    {G : SimpleGraph (Fin n)} {s t : Fin n} {d : Fin n → ℕ} {p : G.Walk s t}
    {f : Span p.length → Fin n → ℝ}

/-- The measured scale selects both samplers. A returned pair comes
with a guarantee on the later, freshly calibrated middle writer. -/
theorem Menu.probe_meets (z : Menu n w b) (r : Rules n w b U D P)
    (h : World p P d D σ γ f) (hw : Bounded (core G s t) w)
    (I : Span p.length) (e : Tag b)
    (hd : Near G (p.getVert I.left) (p.getVert I.right) (height e))
    (hl : height e ≤ 32*(w+1)*I.len) :
    Meets (z.probe P d G (p.getVert I.left) (p.getVert I.right) e)
      ((z.engine P d G).Good G (p.getVert I.left) (p.getVert I.right) w
        (Portal.price w (bits b) U D P*loadAt d f I) (Portal.hazard w (bits b) P))
      (trialPrice n w b P D*loadAt d f I) (trialRisk b P) := by
  let T := unitPrice P D*loadAt d f I
  have hm : 1 ≤ reach n w b * height e := by
    unfold reach Thin.up height
    exact Nat.mul_pos (by positivity) (by positivity)
  have hb : (tape (z.boundary e):ℝ) ≤ (bitsBound w (bits b):ℝ)*loadAt d f I :=
    le_trans (by exact_mod_cast grid_tape r.rank r.pins (z.boundary e))
      (le_mul_of_one_le_right (by positivity) (h.load_ge I))
  have hcost : T+(bits b:ℝ)*((tape (z.boundary e):ℝ)+(grid n w 1 b).calls*T) ≤
      trialPrice n w b P D*loadAt d f I := by
    refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (add_le_add hb le_rfl) (Nat.cast_nonneg _))) ?_
    exact le_of_eq (by unfold trialPrice; dsimp only [T]; ring)
  rw [probe,trialRisk]
  refine Meets.weaken ?_ (fun _ x => x) hcost le_rfl
  refine (h.clock I hm (r.radius e hl)).seq (by positivity) ?_
  intro a ha
  have hj := r.boundaries z e ha (h.rank hw I) (distinct h I) hd
    (by rw [h.length I]; exact hl) h.fine
  refine hj.send ?_
  rintro _ ⟨⟨u,v⟩,rfl,hs⟩
  have hu : (page w b e).Limits n U P := ⟨r.limits.wide,r.limits.precise⟩
  exact ⟨hs,h.portal hw I (z.portal e) (r.fit e) hu r.spread hd hl hs⟩

end PathPrinting.Blocks.Outer
