module

public import PathPrinting.ReplayStack
public import PathPrinting.Fees

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.CutPlan.Answers

open SimpleGraph Hash Direction
variable {V : Type} [Fintype V] {G : SimpleGraph V} {Q : CutPlan G}
  {σ : Q.Seeds} {r L : ℕ} {R : Answers V r L} {f : V ↪ Bits r}
  {c : V → ℕ} {τ : Fin L → Seed r}

omit [Fintype V] in
theorem meteredCount_eq (next : Next V) (y : V) (n : ℕ) (x : V) :
    meteredCount next y n x =
      (countFirst next y n x, min n (countFirst next y n x + 1)) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    cases h : next x y with
    | none => simp [meteredCount, countFirst, h]
    | some e =>
      rcases e with ⟨u,v⟩
      simp only [meteredCount, countFirst, h, ih]
      congr 1 <;> omega

theorem Correct.stable {D : Answers V r L} (h : R.Correct σ f c τ)
    (hd : D.Correct σ f c τ) (hQ : Q.Valid) (hr : Q.rootOK σ)
    {s : Stack r L} {x : V} (hi : s.length ≤ Q.m)
    (hx : x ∈ Q.route.support) (hs : Held σ f c τ x s)
    {k : ℕ} (hk : s.length ≤ k) :
    let A := Q.stamps σ x k
    let C := R.calls σ f
    let E := D.calls σ f
    C.boundary s A x = E.boundary s A x ∧
    C.prepare s A x = E.prepare s A x ∧
    C.cross s A x = E.cross s A x ∧
    C.scansUsed s A x = E.scansUsed s A x := by
  classical
  obtain ⟨a,b,w,hw,_,hws⟩ := Q.realized hQ σ hr x hx s.length hi
  have hxw : x ∈ w.support := (hws x).mpr ⟨hx, Reachable.rfl⟩
  let p := w.dropUntil x hxw
  have hp : p.IsSubwalk Q.route := (w.isSubwalk_dropUntil hxw).trans hw
  have hreach : ∀ z ∈ p.support, (Q.graph σ x s.length).Reachable x z := by
    intro z hz
    exact ((hws z).mp ((w.isSubwalk_dropUntil hxw).support_subset hz)).2
  have hinterval : Q.Interval σ s.length w := ⟨hw, by
    intro z
    rw [← Q.graph_eq σ s.length ((hws a).mp w.start_mem_support).2]
    rw [hws z]
    constructor
    · rintro ⟨hz, hzreach⟩
      exact ⟨hz, ((hws a).mp w.start_mem_support).2.symm.trans hzreach⟩
    · rintro ⟨hz, hzreach⟩
      exact ⟨hz, ((hws a).mp w.start_mem_support).2.trans hzreach⟩⟩
  obtain ⟨q,hq⟩ := route_target hQ hx
  have hb : (R.calls σ f).boundary s (Q.stamps σ x k) x =
      (D.calls σ f).boundary s (Q.stamps σ x k) x := by
    rw [h.boundary hQ hr hi hx hs hk q hq,
      hd.boundary hQ hr hi hx hs hk q hq]
  have he : (R.calls σ f).finish s (Q.stamps σ x k) x = b := by
    rw [Calls.finish, h.boundary hQ hr hi hx hs hk q hq]
    exact hinterval.endpoint hQ hxw q hq
  have scans (T : Answers V r L) (ht : T.Correct σ f c τ) (P : Sym2 V → Bool) :
      Scans p P (T.first s.length (Q.filterAt σ (Q.stamps σ x k) s.length) P) := by
    rw [Q.filterAt_eq σ x hk]
    intro u v z hz
    have hu := hreach u (hz.support_subset z.start_mem_support)
    have hv := hreach v (hz.support_subset z.end_mem_support)
    have huroute := hp.support_subset (hz.support_subset z.start_mem_support)
    have huv : (Q.graph σ u s.length).Reachable u v := by
      rw [← Q.graph_eq σ s.length hu]
      exact hu.symm.trans hv
    rw [Q.graph_eq σ s.length hu]
    exact ht.path hQ s.length hi huroute P z
      (Walk.isPath_of_isSubwalk hz (Walk.isPath_of_isSubwalk hp hQ.path)) huv
  have hc (P : Sym2 V → Bool) (B : ℕ) :
      countFirst (R.first s.length (Q.filterAt σ (Q.stamps σ x k) s.length) P) b B x =
      countFirst (D.first s.length (Q.filterAt σ (Q.stamps σ x k) s.length) P) b B x := by
    rw [countFirst_spec P _ p (scans R h P), countFirst_spec P _ p (scans D hd P)]
  have ho : Q.overloaded x b (Q.marked (Q.stamps σ x k) s.length)
      ((R.calls σ f).one s.length (Q.stamps σ x k)) =
      Q.overloaded x b (Q.marked (Q.stamps σ x k) s.length)
      ((D.calls σ f).one s.length (Q.stamps σ x k)) := by
    ext j
    simp only [CutPlan.overloaded, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    change _ ∨ Q.N^16 < countFirst (R.first s.length _ (Q.singleHit σ (s.length+1) j)) b _ x ↔
      _ ∨ Q.N^16 < countFirst (D.first s.length _ (Q.singleHit σ (s.length+1) j)) b _ x
    rw [hc]
  refine ⟨hb, ?_, ?_, ?_⟩
  · unfold Calls.prepare CutPlan.prepare
    rw [he, show (D.calls σ f).finish s (Q.stamps σ x k) x = b by
      rw [Calls.finish, ← hb]; exact he]
    rw [ho]
    simp only [Answers.calls]
    rw [hc]
  · unfold Calls.cross
    rw [he, show (D.calls σ f).finish s (Q.stamps σ x k) x = b by
      rw [Calls.finish, ← hb]; exact he]
    exact (scans R h _ p (Walk.isSubwalk_rfl _)).trans
      (scans D hd _ p (Walk.isSubwalk_rfl _)).symm
  · unfold Calls.scansUsed
    rw [he, show (D.calls σ f).finish s (Q.stamps σ x k) x = b by
      rw [Calls.finish, ← hb]; exact he]
    simp only [CutPlan.meteredPrepare, Answers.calls, meteredCount_eq, hc]

end PathPrinting.Forest.CutPlan.Answers
