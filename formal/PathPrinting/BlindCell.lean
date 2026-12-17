module

public import PathPrinting.MeterWriter

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.CutPlan.Meter

open SimpleGraph Hash SeedWalk Terminal
variable {V A : Type} [Fintype V] {G : SimpleGraph V} {Q : CutPlan G} {r L : ℕ}
  (D : Meter Q r L) (q : G.Walk Q.source Q.target)

omit [Fintype V] in
theorem reindex_store (x : Q.Control r L) (lim : Limits) (B n : ℕ) :
    (x.reindex q).store lim B n = x.store lim B n := by
  rfl

omit [Fintype V] in
theorem reindex_unpack (lim : Limits) (B : ℕ) (z : Option (Cell V lim B)) :
    unpack (Q.reindex q) r L z =
      (unpack Q r L z).map (fun p => (p.1.reindex q,p.2)) := by
  cases z with
  | none => rfl
  | some z =>
    rcases z with ⟨phase,x,depth,bits,m⟩
    cases h : Frame.read r L lim.frame depth.val
        (getArray lim.stamp Q.L bits.bytes).2 with
    | none =>
      have h' : Frame.read r L lim.frame depth.val
          (getArray lim.stamp (Q.reindex q).L bits.bytes).2 = none := h
      simp [unpack,h,h']
    | some p =>
      rcases p with ⟨s,tail⟩
      have h' : Frame.read r L lim.frame depth.val
          (getArray lim.stamp (Q.reindex q).L bits.bytes).2 = some (s,tail) := h
      cases phase <;> simp [unpack,h,h',Control.reindex] <;> rfl

theorem reindex_tick (lim : Limits) (B : ℕ) (w : Bool) :
    (D.reindex q).tick lim B w = D.tick lim B w := by
  funext z
  simp only [tick,reindex_unpack]
  cases h : unpack Q r L z with
  | none => rfl
  | some p =>
    rcases p with ⟨x,n⟩
    simp only [Option.map_some]
    rw [reindex_guard,Paid.send_send]
    congr 1
    funext a
    rcases a with _ | ⟨y,m,out⟩
    · simp [shiftReply,stopped,reindex_visit,
        show Calls.charge (Q.reindex q) = Calls.charge Q from rfl]
    · simp [shiftReply,reindex_store]

theorem reindex_writer (cut : A → Q.Seeds) (tag : A → Fin L → Seed r)
    (k T a K M : ℕ) (δ : ℝ) :
    (D.reindex q).writer cut tag k T a K M δ = D.writer cut tag k T a K M δ := by
  unfold writer
  congr 1
  funext z w
  exact (D.reload (cut z) (tag z)).reindex_tick q _ _ w

end PathPrinting.Forest.CutPlan.Meter
