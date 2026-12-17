module

public import PathPrinting.JournalCost
public import PathPrinting.TraversalCost
public import PathPrinting.ExecutionLog
public import PathPrinting.SourceWeight

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.CutPlan

open SimpleGraph Hash Direction
variable {V : Type} [Fintype V] {G : SimpleGraph V} {Q : CutPlan G}
  {σ : Q.Seeds} {r L : ℕ} {R : Answers V r L} {f : V ↪ Bits r}
  {c : V → ℕ} {τ : Fin L → Seed r} {B m : ℕ} {write : Bool}
  {b : Q.Control r L} {out : List V} {ts : List (ℕ × V)}

theorem Calls.Regular.fees {C : Q.Calls r L}
    (h : C.Regular σ (Q.start r L) b out ts) (c : V → ℕ) :
    let rows := C.logRows (Q.start r L) b ts
    C.totalLoad σ c (Q.start r L) b ts ≤ ∑ i : Fin rows.length, fee σ c (rows.get i) := by
  intro rows
  have hg := h.load c
  have hn := reserve_nonneg σ c b.pin b.frames
  have he : (rows.map (fee σ c)).sum = ∑ i : Fin rows.length, fee σ c (rows.get i) := by
    rw [← Fin.sum_ofFn]
    congr 1
    exact (List.ofFn_getElem_eq_map rows (fee σ c)).symm
  rw [← he]
  apply (le_add_of_nonneg_right hn).trans
  simpa only [rows,start,reserve,add_zero] using hg

def loadFactor (Q : CutPlan G) (L W : ℕ) : ℝ :=
  let d : ℝ := Q.loadBound W
  (1+d+d^2)*(3*Q.feeFactor L)

/-- Every processed prefix pays its weighted query allowances, including
resumptions, from its actual entered components. No local cost, parent
map, disjointness, omission or ancestry premise is required. -/
theorem Answers.Correct.load (hR : R.Correct σ f c τ)
    (hQ : Q.Valid) (hr : Q.rootOK σ) (hs : Q.Safe σ) (hm : Q.h Q.m = 1)
    (hc : ∀ z, 1 ≤ c z) (ht : Q.Tagged σ f c τ)
    (h : (R.calls σ f).Guarded B write (Q.start r L) 0 b m out ts) :
    let C := R.calls σ f
    let M := ∑ z, c z
    let W := ∑ z ∈ zone G Q.source, c z
    C.totalLoad σ c (Q.start r L) b ts ≤ Q.loadFactor L M *
      (ts.map (fun a => baseAt σ c a.2 a.1)).sum ∧
    C.totalLoad σ c (Q.start r L) b ts ≤ Q.loadFactor L M * Real.sqrt B *
      Real.sqrt (((Q.m+1:ℕ):ℝ) * W) := by
  intro C M W
  let rows := C.logRows (Q.start r L) b ts
  obtain ⟨_,_,⟨o,reg⟩,hmap,_⟩ := hR.journal hQ hr hs hm hc ht h
  obtain ⟨_,_,j,p,D,hcounter,hb,hl,_,hp,_⟩ := hR.archive hQ hr hs hm hc ht h
  have hf := reg.fees c
  have hlc := D.local_fee hl hp
  have hpos : 0 ≤ 3*Q.feeFactor L := mul_nonneg (by norm_num) (Q.feeFactor_nonneg L)
  let A := D.account hQ hr hc ht
  have htotal := A.total _ _ hpos hlc
  have hbound := A.source_rehearsal _ _ hpos hlc B (hcounter.le.trans hb)
  refine ⟨?_,hf.trans hbound⟩
  have he : (ts.map (fun a => baseAt σ c a.2 a.1)).sum =
      ∑ i : Fin rows.length, j.entries.base c i := by
    conv_lhs => rw [← hmap, List.map_map]
    rw [← Fin.sum_ofFn]
    congr 1
    exact (List.ofFn_getElem_eq_map rows (fun a => baseAt σ c a.2 a.1.length)).symm
  rw [he]
  exact hf.trans htotal

end PathPrinting.Forest.CutPlan
