module

public import PathPrinting.BranchCodes
public import PathPrinting.PathCalls
public import PathPrinting.GoodTag
public import PathPrinting.Terminals

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.CutPlan.Answers

open SimpleGraph Hash Direction
variable {V : Type} [Fintype V] {G : SimpleGraph V} {Q : CutPlan G}
  {σ : Q.Seeds} {r L : ℕ} {R : Answers V r L} {f : V ↪ Bits r}
  {c : V → ℕ} {τ : Fin L → Seed r} {x : V} {s : Stack r L}

/-- Reconstruct the filter of the current level and, if a tag is found,
decode in the checkpoint prior to the one holding the tag. This works
with child-level stamps at a resumed parent as well as on entry. -/
theorem Correct.boundary (h : R.Correct σ f c τ) (hQ : Q.Valid) (hr : Q.rootOK σ)
    (hi : s.length ≤ Q.m) (hx : x ∈ Q.route.support) (hs : Held σ f c τ x s)
    {k : ℕ} (hk : s.length ≤ k) (q : G.Walk x Q.target) (hq : q.IsPath) :
    (R.calls σ f).boundary s (Q.stamps σ x k) x =
      Forest.scan (outside (Q.graph σ x s.length)) q := by
  classical
  have hrx : (Q.graph σ x 0).Reachable x Q.target := by
    have hp := root_interval hQ hr
    exact (((hp.support x).mp hx).2.symm.trans hr : (Q.graph σ Q.source 0).Reachable x Q.target)
  unfold Calls.boundary
  split
  · rename_i he
    have hlen : s.length = 0 := by simp_all only [List.isEmpty_iff, List.length_nil]
    rw [hlen]
    exact ((scan_inside hQ.forest (G.deleteEdges_le _) q hq).mpr hrx).symm
  change R.recover σ f s (Q.stamps σ x k) x = _
  unfold recover
  rw [filterAt_eq σ x hk]
  cases he : saved s with
  | none =>
    rw [filterAt_eq σ x (Nat.zero_le k)]
    exact h.path hQ _ (Nat.zero_le _) hx _ q hq hrx
  | some a =>
    rcases a with ⟨j,a⟩
    obtain ⟨hj,e,hdec⟩ := hs j a he
    obtain ⟨hext,ex,U,D,cert⟩ := hdec
    have hj' := hj.trans (latest_le s)
    have hread := h.read j (hj'.trans hi) x hx a cert.2.1
    obtain ⟨_,z,_,hz⟩ := replay_tag f hQ.forest
      (show Q.graph σ x j ≤ G from G.deleteEdges_le _) (Q.graph_anti σ x hj) hext c τ a cert
    obtain ⟨⟨p⟩,hlookup,hscan⟩ := hz x Reachable.rfl
    dsimp only
    rw [filterAt_eq σ x (hj'.trans hk), hlookup _ hread, Option.bind_some,
      h.scan j (hj'.trans hi) x hx _ p.bypass p.bypass_isPath]
    exact (hscan p.bypass p.bypass_isPath q hq).2 _ (Q.graph_anti σ x (latest_le s))

/-- Compute the recorded decision using just the exact component answers.
In particular a missing exit does not trigger a tag search. -/
theorem Correct.record (h : R.Correct σ f c τ) (hQ : Q.Valid) (hr : Q.rootOK σ)
    (hc : ∀ z, 1 ≤ c z) (ht : Q.Tagged σ f c τ)
    (hi : s.length ≤ Q.m) (hx : x ∈ Q.route.support) (hs : Held σ f c τ x s) :
    let C := R.calls σ f
    let A := Q.stamps σ x s.length
    Decision f c τ G (Q.graph σ x (latest s)) (Q.graph σ x s.length) x Q.target
      ((C.boundary s A x).getD (x,x)) (C.code s A x) := by
  obtain ⟨q,hq⟩ := route_target hQ hx
  dsimp only [Calls.code]
  rw [h.boundary hQ hr hi hx hs le_rfl q hq]
  exact h.decision hQ hc ht s hi hx q hq

/-- Discharge the machine contract. No checkpoint, endpoint or ordered
interval is passed as input to the component queries. -/
theorem Correct.exact (h : R.Correct σ f c τ) (hQ : Q.Valid) (hr : Q.rootOK σ)
    (hc : ∀ z, 1 ≤ c z) (ht : Q.Tagged σ f c τ) :
    (R.calls σ f).Exact σ (fun x s => s.length ≤ Q.m ∧ Held σ f c τ x s) := by
  refine ⟨⟨Nat.zero_le _,held_nil⟩,?_,?_,?_,?_⟩
  · intro s x y p hp hg z hz k hk _
    obtain ⟨hz',hxz⟩ := (hp.support z).mp hz
    have hs := hg.2.move (hxz.mono (Q.graph_anti σ x (latest_le s)))
    obtain ⟨q,hq⟩ := route_target hQ hz'
    rw [Calls.finish,h.boundary hQ hr hg.1 hz' hs hk q hq]
    exact hp.endpoint hQ hz q hq
  · intro s x y p hp hg hi z hz rem _ _
    refine ⟨hi,hg.2.push rem _ ?_ ((hp.support z).mp hz).2⟩
    intro a ha
    have hd := h.record hQ hr hc ht hg.1 (hp.sub.support_subset p.start_mem_support) hg.2
    dsimp only at hd
    rw [ha] at hd
    exact ⟨_,hd⟩
  · intro i hi x y p hp j _
    exact h.scans hQ i hi.le p hp i le_rfl _
  · intro i hi x y p hp k hk _
    exact h.scans hQ i hi.le p hp k hk _

end PathPrinting.Forest.CutPlan.Answers
