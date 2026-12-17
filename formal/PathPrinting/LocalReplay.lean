module

public import PathPrinting.SingleCall

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.CutPlan.Meter

open SimpleGraph Hash Direction
variable {V : Type} [Fintype V] {G : SimpleGraph V} {Q : CutPlan G} {r L : ℕ}
  (D : Meter Q r L)

def boundary (s : Stack r L) (A : Q.Stamps) (x : V) : Paid (Option (V × V)) :=
  if s.isEmpty then Paid.ret none else
    let P := outside (Q.filterAt D.σ A s.length)
    match saved s with
    | none => D.edge 0 (Q.filterAt D.σ A 0) x P x Q.target
    | some (j,a) =>
      let K := Q.filterAt D.σ A j
      Paid.seq (D.read j K x a) fun reply =>
        match unrank D.f reply with
        | none => Paid.ret none
        | some z => D.edge j K x P x z

theorem boundary_cap (s : Stack r L) (A : Q.Stamps) (x : V) :
    Paid.Bound (D.boundary s A x) (2*D.cap) := by
  unfold boundary
  split
  · exact Paid.ret_bound _ _
  · split
    · exact (D.edge_cap _ _ _ _ _ _).weaken (by omega)
    · rename_i j a he
      apply Paid.Bound.weaken ((D.read_cap j _ x a).seq (N := D.cap) ?_) (by omega)
      intro reply
      split
      · exact Paid.ret_bound _ _
      · exact D.edge_cap _ _ _ _ _ _

variable {D} {x : V}

theorem Ready.boundary (h : D.Ready) {s : Stack r L}
    (hx : x ∈ Q.route.support) (hi : s.length ≤ Q.m)
    (hs : Held D.σ D.f D.c D.τ x s) {k : ℕ} (hk : s.length ≤ k)
    {R : Answers V r L} (hr : R.Correct D.σ D.f D.c D.τ) :
    let A := Q.stamps D.σ x k
    Paid.Meets (D.boundary s A x) (· = (R.calls D.σ D.f).boundary s A x)
      (2*D.unit x (readLevel s)) (2*D.δ) := by
  classical
  dsimp only
  have hrx : (Q.graph D.σ x 0).Reachable x Q.target := by
    have hp := root_interval h.sound.valid h.sound.root
    exact (((hp.support x).mp hx).2.symm.trans h.sound.root :
      (Q.graph D.σ Q.source 0).Reachable x Q.target)
  unfold Meter.boundary Calls.boundary
  split
  · exact Paid.ret_meets rfl (mul_nonneg (by norm_num) (D.unit_nonneg _ _))
      (mul_nonneg (by norm_num) (le_of_lt h.risk))
  · change Paid.Meets _ (· = R.recover D.σ D.f s (Q.stamps D.σ x k) x) _ _
    unfold Answers.recover
    rw [filterAt_eq D.σ x hk]
    cases he : saved s with
    | none =>
      simp only [he, readLevel, Option.map_none, Option.getD_none]
      rw [filterAt_eq D.σ x (Nat.zero_le k)]
      obtain ⟨p⟩ := hrx
      have hp := p.bypass_isPath
      have hg := h.edge hx (Nat.zero_le Q.m) (outside (Q.graph D.σ x s.length))
        p.bypass hp Reachable.rfl
      rw [hr.scan 0 (Nat.zero_le _) x hx _ p.bypass hp]
      exact hg.weaken (fun _ hz => hz) (by have := D.unit_nonneg x 0; linarith)
        (by linarith [h.risk])
    | some a =>
      rcases a with ⟨j,a⟩
      obtain ⟨hj,e,hdec⟩ := hs j a he
      obtain ⟨hext,ex,U,B,cert⟩ := hdec
      have hj' := hj.trans (latest_le s)
      obtain ⟨_,z,_,hz⟩ := replay_tag D.f h.sound.valid.forest
        (show Q.graph D.σ x j ≤ G from G.deleteEdges_le _)
        (Q.graph_anti D.σ x hj) hext D.c D.τ a cert
      obtain ⟨⟨p⟩,hlookup,hscan⟩ := hz x Reachable.rfl
      simp only [he, readLevel, Option.map_some, Option.getD_some]
      rw [filterAt_eq D.σ x (hj'.trans hk)]
      have hread := hr.read j (hj'.trans hi) x hx a cert.2.1
      rw [hlookup _ hread, Option.bind_some,
        hr.scan j (hj'.trans hi) x hx _ p.bypass p.bypass_isPath]
      have hm := (h.read hx (hj'.trans hi) a).seq
        (f := fun reply => match unrank D.f reply with
          | none => Paid.ret none
          | some z => D.edge j (Q.graph D.σ x j) x
              (outside (Q.graph D.σ x s.length)) x z)
        (R := (· = scan (outside (Q.graph D.σ x s.length)) p.bypass))
        (le_of_lt h.risk) (fun reply hreply => by
        rw [hlookup _ hreply]
        exact h.edge hx (hj'.trans hi) _ p.bypass p.bypass_isPath Reachable.rfl)
      convert hm using 1 <;> ring

end PathPrinting.Forest.CutPlan.Meter
