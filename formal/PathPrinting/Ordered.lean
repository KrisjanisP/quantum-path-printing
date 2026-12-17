module

public import PathPrinting.ChildrenRun
public import PathPrinting.Terminals

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.CutPlan

open SimpleGraph
variable {V : Type} [Fintype V] {G : SimpleGraph V} {Q : CutPlan G}
  {σ : Q.Seeds} {r L : ℕ} {C : Q.Calls r L} {ok : V → Stack r L → Prop}
  {x y : V}

def start (Q : CutPlan G) (r L : ℕ) : Q.Control r L := ⟨.enter,[],fun _ => 0,Q.source⟩

def stop (Q : CutPlan G) (r L : ℕ) : Q.Control r L := ⟨.back,[],fun _ => 0,Q.target⟩

namespace Calls

/-- Induction on the levels left. Each push prepares the complete parent
interval once, and `children` processes the suffix until the frame pops. -/
theorem Exact.returns (h : C.Exact σ ok)
    (hQ : Q.Valid) (hr : Q.rootOK σ) (hs : Q.Safe σ) (hm : Q.h Q.m = 1)
    (d : ℕ) (s : Stack r L) (hd : s.length + d = Q.m)
    (p : G.Walk x y) (hp : Q.Interval σ s.length p) (hok : ok x s) :
    C.Returns σ s p := by
  induction d generalizing x y s with
  | zero =>
    have hi : s.length = Q.m := hd
    obtain ⟨rfl,ht⟩ := hp.terminal hQ hr hs hi hm
    have hv : Q.Visits σ (s.length+1) p [] := by rw [hi]; exact visits_nil _ _ _
    refine ⟨[(s.length,x)],?_,hv.enter hi.le hp⟩
    rw [ht]
    have he : C.step ⟨.enter,s,Q.stamps σ x s.length,x⟩ =
        some (⟨.back,s,Q.stamps σ x s.length,x⟩,[]) := by simp [step,hi]
    exact Regular.more he rfl Reachable.rfl (.done _)
  | succ d ih =>
    have hi : s.length < Q.m := by omega
    let A := Q.stamps σ x s.length
    let n := (p.edges.filter (outside (Q.graph σ x (s.length+1)))).length
    obtain ⟨he,hb⟩ := Q.prepare_count hQ σ _ p hp.sub hp.support (C.one s.length A)
      (C.many s.length A) (h.single _ hi p hp)
      (h.combined _ hi p hp _ le_rfl (Nat.le_succ _))
    have hn : n ≤ Q.L*Q.N^16 := Nat.le_of_add_le_add_left hb
    have hprep : C.prepare s A x = (Q.stamps σ x (s.length+1),n+1) := by
      unfold prepare A
      rw [h.finish s p hp hok x p.start_mem_support _ le_rfl (Nat.le_succ _),he,Nat.add_comm 1]
    have hstep : C.step ⟨.enter,s,A,x⟩ =
        some (⟨.enter,⟨n+1,C.code s A x⟩ :: s,Q.stamps σ x (s.length+1),x⟩,[]) := by
      simp [step,hi.ne,hi,hprep,show n+1 ≤ 1 + Q.L*Q.N^16 by omega]
    obtain ⟨ts,hc,hv⟩ := h.children hQ s hi p hp hok
      (fun t ht _ _ w hw hwok => ih t (by omega) w hw hwok)
      n p p.isSubwalk_rfl hp.whole rfl hn
    exact ⟨(s.length,x)::ts,.more hstep rfl Reachable.rfl hc,hv.enter hi.le hp⟩

/-- Ordered streaming and component coverage for the same control trace.
The source is the initial write. No separate decomposition of the path
or list of children is given to the controller. -/
theorem Exact.regular (h : C.Exact σ ok)
    (hQ : Q.Valid) (hr : Q.rootOK σ) (hs : Q.Safe σ) (hm : Q.h Q.m = 1) :
    ∃ out ts, C.Regular σ (Q.start r L) (Q.stop r L) out ts ∧
      Q.source :: out = Q.route.support ∧ Q.route.support.Nodup ∧
      Q.Visits σ 0 Q.route ts ∧ (ts.map (fun a => Q.H a.1)).sum = Q.fullCounter σ := by
  obtain ⟨ts,run,hv⟩ := h.returns hQ hr hs hm Q.m [] (by simp) Q.route
    (root_interval hQ hr) h.initial
  refine ⟨Q.route.support.tail,ts,run,?_,hQ.path.support_nodup,hv,hv.counter⟩
  exact (show ∀ {a b : V} (w : G.Walk a b), a :: w.support.tail = w.support by
    intro a b w; cases w <;> simp) Q.route

theorem Exact.ordered (h : C.Exact σ ok)
    (hQ : Q.Valid) (hr : Q.rootOK σ) (hs : Q.Safe σ) (hm : Q.h Q.m = 1) :
    ∃ out ts, C.Run (Q.start r L) (Q.stop r L) out ts ∧
      Q.source :: out = Q.route.support ∧ Q.route.support.Nodup ∧
      Q.Visits σ 0 Q.route ts ∧ (ts.map (fun a => Q.H a.1)).sum = Q.fullCounter σ := by
  obtain ⟨out,ts,reg,rest⟩ := h.regular hQ hr hs hm
  exact ⟨out,ts,reg.run,rest⟩

end Calls
end PathPrinting.Forest.CutPlan
