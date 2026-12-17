module

public import PathPrinting.ShotSurvey

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Dial
open Paid Board

variable {V I : Type} [Fintype V] {G D : SimpleGraph V} (C : Dial V)

theorem count_bound (D : SimpleGraph V) (x y : V) (H : ℕ) :
    Bound (C.countProbe D x y H) C.stride := by
  have hr := C.shared_bound D H x y
  rw [← C.countProbe_eq] at hr
  intro z hz
  exact hr _ (PMF.mem_support_map_iff _ _ _ |>.mpr ⟨z,hz,rfl⟩)

variable [DecidableEq V]

/-- Reject on a large first count. At a coincident tail a small first
count already suffices and the second sensor is never invoked. -/
def lastCounts (D : SimpleGraph V) (e : D.edgeSet) (u : V) (s : V × V) (H : ℕ) :=
  let E := D.deleteEdges {e.val}
  (C.countProbe E s.1 s.2 (4*H)).seq fun a =>
    if low (some a) ∧ s.1 ≠ u then
      (C.countProbe E s.1 u H).send fun b => !low (some b)
    else ret (low (some a) && decide (s.1 = u))

open scoped Classical in
theorem lastCounts_eq (D : SimpleGraph V) (e : D.edgeSet) (u : V) (s : V × V) (H : ℕ) :
    (C.lastCounts D e u s H).map Prod.fst =
    (endMeter C.P C.c C.i D e u (fun _ => H) s).map
      (fun z => decide (passes s.1 u z.1 z.2)) := by
  let E := D.deleteEdges {e.val}
  let p := (C.P.shared C.c (4*H) C.i E s.1 s.2).seq fun a =>
    if a ≤ 5/12 ∧ s.1 ≠ u then
      (C.P.shared C.c H C.i E s.1 u).send (fun b => (a,b))
    else ret (a,0)
  let f (z : ℝ × ℝ) := decide (passes s.1 u z.1 z.2)
  have he : C.lastCounts D e u s H = p.send f := by
    simp only [p,E,lastCounts,← C.countProbe_eq,seq_send,send_seq,low_some_iff]
    congr 1
    funext a
    by_cases ha : (a.val:ℝ)/C.P.shots ≤ 5/12
    · by_cases hx : s.1 = u
      · simp [hx,ha,send_ret,f,passes,(low_some_iff a).mpr ha]
      · simp [hx,ha,send_send,f,passes,high_eq,signal]
        congr 1
    · have hno : low (some a) = false := Bool.eq_false_iff.mpr (mt (low_some_iff a).mp ha)
      simp [ha,send_ret,f,passes,hno]
  have hend : endMeter C.P C.c C.i D e u (fun _ => H) s = p.map Prod.fst := by
    unfold endMeter
    dsimp only [p,E]
    congr 2
    funext a
    by_cases h : a ≤ 5/12 ∧ s.1 ≠ u <;> simp only [h,↓reduceIte]
  rw [he,hend]
  simp only [Paid.send,PMF.map_comp,Function.comp_def,f]

theorem lastCounts_bound (D : SimpleGraph V) (e : D.edgeSet) (u : V) (s : V × V) (H : ℕ) :
    Bound (C.lastCounts D e u s H) (C.stride+C.stride) := by
  simp only [lastCounts]
  apply (C.count_bound _ _ _ _).seq
  intro a
  split
  · exact (C.count_bound _ _ _ _).send _
  · exact ret_bound _ _

variable [Fintype I] {w : Bounds} (S : Socket G I) (r : Reserve w G D C.P)

def lastJob (e : D.edgeSet) (u : V) (s : V × V) (q : ℕ) (hq : 2+q ≤ 5*w.N) :
    Job (stock S C.c w) 0 1 0 (C.lastCounts D e u s (2^q)) := by
  unfold lastCounts
  rw [← show 2^(2+q) = 4*2^q from pow_add 2 2 q]
  apply (C.probeJob S Nat.one_pos s.1 s.2 _ (r.along e hq)).seq (b := 0)
  intro a
  split
  · exact (C.probeJob S Nat.one_pos s.1 u _ (r.along e (by omega))).map _
  · exact Job.pure _

def lastRead (hl : 4+C.K+C.g ≤ 5*w.N) (e : D.edgeSet) (u : V) (s : V × V) :
    FixedRead (stock S C.c w) (((C.K+1)+(1+1))*C.stride)
      (decidePair u (C.final D e u) (some s)) := by
  rw [decidePair,final,PMF.map_bind,Nat.add_mul,Nat.add_mul 1,one_mul]
  apply (C.heightRead S r hl s).bindIf (valid (2+C.K+C.g))
    (fun _ hs => valid_of_height (C.height_exponent D s hs)) false
  intro H h
  have hq := h.2
  rw [h.1,← C.lastCounts_eq]
  exact FixedRead.settle (C.lastJob S r e u s _ (by omega)) (C.lastCounts_bound D e u s _)

end PathPrinting.Electrical.Dial
