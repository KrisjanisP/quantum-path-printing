module

public import PathPrinting.BandRatio
public import PathPrinting.EndTest

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph GraphFlow Flow Confidence Schedule Balls Paid Forest

variable {V : Type} [Fintype V] {G D : SimpleGraph V} {x y u v : V}
  {p : D.Walk x y} {e : D.edgeSet} {c : V → ℕ} {P : Settings}
  {i : Fin (P.clocks+1)} {L : ℕ} {T : ℝ}

def endMeter (P : Settings) (c : V → ℕ) (i : Fin (P.clocks+1))
    (D : SimpleGraph V) (e : D.edgeSet) (u : V) (scale : V × V → ℕ)
    (w : V × V) : PMF (ℝ × ℝ) := by
  classical
  exact ((P.shared c (4*scale w) i (D.deleteEdges {e.val}) w.1 w.2).seq fun a =>
    if a ≤ 5/12 ∧ w.1 ≠ u then
      (P.shared c (scale w) i (D.deleteEdges {e.val}) w.1 u).send (fun b => (a,b))
    else ret (a,0)).map Prod.fst

theorem Tuned.final_read (h : Tuned G x y c L P i T) (hd : D ≤ G)
    (hp : p.length = D.dist x y) (hin : Inside G x L p)
    (he : e.val = s(u,v)) (herr : 5*P.θ < 1/24)
    (scale : V × V → ℕ) (w : V × V) (q : D.Walk w.1 w.2)
    (hq : q.IsSubwalk p) (hlen : 0 < q.length) (hql : q.length ≤ scale w)
    (hL : 4*scale w ≤ L) :
    miss (endMeter P c i D e u scale w)
      (fun z => FinalRead q e u (scale w) (5*P.θ) z.1 z.2) ≤ 2*P.η := by
  classical
  have hscale : 1 ≤ scale w := by omega
  have h4 : 1 ≤ 4*scale w := by omega
  have hsmall : scale w ≤ L := by omega
  have hinside := hin.sub hq
  have hw1 := hinside _ q.start_mem_support
  have hw2 := hinside _ q.end_mem_support
  have hne : w.1 ≠ w.2 := by
    intro eq
    have hdist := length_eq_dist_of_subwalk hp hq
    have hd0 : D.dist w.1 w.2 = 0 := by rw [eq, SimpleGraph.dist_self]
    rw [hd0] at hdist
    omega
  have hdel : D.deleteEdges {e.val} ≤ G := (D.deleteEdges_le _).trans hd
  have hfirst := (h.read hdel h4 hL hw1 hw2).reply
  have hreal : (q.length : ℝ) ≤ scale w := by exact_mod_cast hql
  have hpos : (0 : ℝ) < scale w := by exact_mod_cast hscale
  let good : ℝ × ℝ → Prop := fun z => FinalRead q e u (scale w) (5*P.θ) z.1 z.2
  have mkGood (a b : ℝ)
      (ha : Accurate (D.deleteEdges {e.val}) w.1 w.2 (4*scale w) (5*P.θ) a)
      (hb : a ≤ 5/12 → e.val ∈ q.edges → w.1 ≠ u →
        Accurate (D.deleteEdges {e.val}) w.1 u (scale w) (5*P.θ) b) :
      good (a,b) := by
    refine ⟨hne,hreal,hpos,herr,?_,hb⟩
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using ha
  unfold endMeter
  simp only [Paid.seq, miss, PMF.toOuterMeasure_map_apply]
  change miss ((P.shared c (4*scale w) i (D.deleteEdges {e.val}) w.1 w.2).bind
    (fun z => ((if z.1 ≤ 5/12 ∧ w.1 ≠ u then
      (P.shared c (scale w) i (D.deleteEdges {e.val}) w.1 u).send (fun b => (z.1,b))
      else ret (z.1,0))).map (fun b => (b.1,z.2+b.2))))
    (fun z => good z.1) ≤ 2*P.η
  have hf : miss (P.shared c (4*scale w) i (D.deleteEdges {e.val}) w.1 w.2)
      (fun z => Accurate (D.deleteEdges {e.val}) w.1 w.2 (4*scale w) (5*P.θ) z.1) ≤ P.η := by
    unfold miss at hfirst ⊢
    rw [PMF.toOuterMeasure_map_apply] at hfirst
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Set.preimage_ofPred_eq] using hfirst
  have hrisk : P.η + P.η = 2*P.η := by ring
  rw [← hrisk]
  apply miss_bind hf h.precision.risk.le
  rintro ⟨a,k⟩ ha
  by_cases ht : a ≤ 5/12 ∧ w.1 ≠ u
  · simp only [ht.1, true_and]
    rw [ite_eq_left ht.2]
    by_cases hem : e.val ∈ q.edges
    · have hu : ClockReuse.Ball G x u L := hinside _ (Walk.mem_support_iff_exists_mem_edges.mpr
        (Or.inr ⟨e.val,hem,by rw [he]; simp⟩))
      have hsecond := (h.read hdel hscale hsmall hw1 hu).reply
      unfold Paid.send miss at hsecond ⊢
      rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
      change miss (P.shared c (scale w) i (D.deleteEdges {e.val}) w.1 u)
        (fun z => good (a,z.1)) ≤ P.η
      apply (miss_mono (ok := fun z =>
        Accurate (D.deleteEdges {e.val}) w.1 u (scale w) (5*P.θ) z.1)
        (fun z hz => mkGood a z.1 ha (fun _ _ _ => hz))).trans
      rw [PMF.toOuterMeasure_map_apply] at hsecond
      simpa only [miss, Set.preimage_ofPred_eq] using hsecond
    · have hall : ∀ z, good (a,z) := fun z => mkGood a z ha (fun _ hm => (hem hm).elim)
      have hz : miss (((P.shared c (scale w) i (D.deleteEdges {e.val}) w.1 u).send
          (fun b => (a,b))).map (fun b => (b.1,k+b.2))) (fun z => good z.1) = 0 := by
        unfold Paid.send miss
        rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
        change miss (P.shared c (scale w) i (D.deleteEdges {e.val}) w.1 u)
          (fun z => good (a,z.1)) = 0
        apply le_antisymm
        · exact (miss_mono (ok := fun _ => True) (fun z _ => hall z.1)).trans_eq (by simp [miss])
        · exact miss_nonneg _ _
      rw [hz]
      exact h.precision.risk.le
  · simp only [ht, ite_false, Paid.ret, PMF.pure_map]
    rw [miss_pure]
    · exact h.precision.risk.le
    · exact mkGood a 0 ha (fun hl _ hn => (ht ⟨hl,hn⟩).elim)

theorem Tuned.end_sound (h : Tuned G x y c L P i T) (hd : D ≤ G)
    (hp : p.length = D.dist x y) (hin : Inside G x L p)
    (he : e.val = s(u,v)) (herr : 5*P.θ < 1/24)
    (scale : V × V → ℕ)
    (hs : ∀ (w : V × V) (q : D.Walk w.1 w.2), q.IsSubwalk p → 0 < q.length →
      q.length ≤ scale w ∧ 4*scale w ≤ L) :
    EndSound p e u (endMeter P c i D e u scale) (2*P.η) := by
  intro w q hq hlen
  obtain ⟨hql,hL⟩ := hs w q hq hlen
  exact (miss_mono (fun _ hz => ⟨scale w, 5*P.θ, hz⟩)).trans
    (h.final_read hd hp hin he herr scale w q hq hlen hql hL)

end PathPrinting.Electrical
