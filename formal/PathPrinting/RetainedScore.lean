module

public import PathPrinting.BandRatio
public import PathPrinting.BatchRun
public import PathPrinting.BallSamples

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph GraphFlow Flow Confidence Schedule Balls Paid Forest Slots
open scoped GraphFlow

variable {V : Type} [Fintype V]

def scores (P : Settings) (c : V → ℕ) (i : Fin (P.clocks+1))
    (D : SimpleGraph V) (K : ℕ) {n : ℕ} (d : Fin n → Option D.edgeSet) :
    Paid (ℕ → ℕ → ℝ) := by
  classical
  exact (Paid.collect n (fun a =>
    Paid.collect (K+1) (fun j =>
      match d a with
      | none => Paid.ret 0
      | some e => P.shared c (2^j.val) i (D.deleteEdges {e.val})
          ((Search.net D).tail e) ((Search.net D).head e)))).send
    (fun z a j => if ha : a < n then if hj : j < K+1 then z ⟨a,ha⟩ ⟨j,hj⟩ else 0 else 0)

theorem Tuned.scores {G D : SimpleGraph V} {x y : V} {c : V → ℕ}
    {L : ℕ} {P : Settings} {i : Fin (P.clocks+1)} {T : ℝ}
    (h : Tuned G x y c L P i T) (hd : D ≤ G) {p : D.Walk x y}
    (hin : Inside G x L p) {K n : ℕ} (hK : 2^K ≤ L)
    (d : Fin n → Option D.edgeSet) :
    Paid.Meets (scores P c i D K d)
      (Tested (Search.net D) p (batchStream d) n K (5*P.θ))
      (n*(((K:ℝ)+1)*T)) (n*(((K:ℝ)+1)*P.η)) := by
  classical
  let probe : Fin n → Fin (K+1) → Paid ℝ := fun a j =>
    match d a with
    | none => Paid.ret 0
    | some e => P.shared c (2^j.val) i (D.deleteEdges {e.val})
        ((Search.net D).tail e) ((Search.net D).head e)
  let good : Fin n → Fin (K+1) → ℝ → Prop := fun a j z =>
    ∀ e, d a = some e → e.val ∈ p.edges →
      Accurate (D.deleteEdges {e.val}) ((Search.net D).tail e) ((Search.net D).head e)
        ((2:ℝ)^j.val) (5*P.θ) z
  have hone (a : Fin n) (j : Fin (K+1)) : Meets (probe a j) (good a j) T P.η := by
    have hj : j.val ≤ K := by omega
    have hlo : 1 ≤ 2^j.val := Nat.one_le_pow _ _ (by omega)
    have hhi : 2^j.val ≤ L := (Nat.pow_le_pow_right (by omega) hj).trans hK
    cases he : d a with
    | none =>
      simp only [probe, he]
      apply ret_meets _ h.nonneg h.precision.risk.le
      intro e heq
      simp [he] at heq
    | some e =>
      have hdel : D.deleteEdges {e.val} ≤ G := (D.deleteEdges_le _).trans hd
      have hm := (pair (D.deleteEdges {e.val}) c ((Search.net D).tail e)
        ((Search.net D).head e) (2^j.val)).estimateAt_spec i P.bits P.shots
        (Search.net_ok _) (h.capacity.valid hdel _ _ hlo) (weight_nonneg _)
        (by exact_mod_cast hlo) h.precision.pos h.precision.bits h.precision.count
        h.precision.risk h.precision.log
      simp only [probe, he, Settings.shared]
      apply hm.weaken _ h.work le_rfl
      intro z hz e' heq hep
      have ee : e' = e := by simpa [he] using heq.symm
      subst e'
      have hend : e.val = s((Search.net D).tail e, (Search.net D).head e) :=
        (Search.net_ok D e).symm
      have hu := hin ((Search.net D).tail e) (Walk.mem_support_iff_exists_mem_edges.mpr
        (Or.inr ⟨e.val,hep,by rw [hend]; simp⟩))
      have hv := hin ((Search.net D).head e) (Walk.mem_support_iff_exists_mem_edges.mpr
        (Or.inr ⟨e.val,hep,by rw [hend]; simp⟩))
      simpa [terminalLayout, Layout.layout, Nat.cast_pow] using hz (h.reuse hdel hlo hhi hu hv)
  have hall := Paid.collect_meets (mul_nonneg (by positivity : 0 ≤ (K:ℝ)+1) h.precision.risk.le)
    (fun a => Paid.collect (K+1) (probe a))
    (fun a z => ∀ j, good a j (z j))
    (fun a => by
      simpa only [Nat.cast_add, Nat.cast_one] using
        (Paid.collect_meets h.precision.risk.le (probe a) (good a) (hone a)))
  apply hall.send
  intro z hz a ha e he hep j hj
  have hjK : j ≤ K := hj.trans (firstIndex_le K (smallAt
    (fun a j => if ha : a < n then if hj : j < K+1 then z ⟨a,ha⟩ ⟨j,hj⟩ else 0 else 0) a))
  have hj' : j < K+1 := by omega
  have he' : d ⟨a,ha⟩ = some e := by simpa [batchStream, ha] using he
  simpa [ha,hj'] using hz ⟨a,ha⟩ ⟨j,hj'⟩ e he' hep

end PathPrinting.Electrical
