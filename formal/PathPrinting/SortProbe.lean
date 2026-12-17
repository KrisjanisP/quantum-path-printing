module

public import PathPrinting.PayRow
public import PathPrinting.ContestInputs
public import PathPrinting.AdmitProbe
public import PathPrinting.RetainedScore

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Dial
open Paid SimpleGraph GraphFlow Flow Confidence Schedule Balls Forest Slots
open scoped GraphFlow

variable {V : Type} [Fintype V]

def countProbe (C : Dial V) (D : SimpleGraph V) (x y : V) (H : ℕ) :
    Paid (Fin (C.P.shots+1)) :=
  (chargedRow (C.P.coin D C.c x y H (C.i,true)) C.P.shots
    (steps (tick C.i) C.P.bits)).send fun z =>
      ⟨hitsIn z, by
        have h : hitsIn z ≤ C.P.shots := by
          unfold hitsIn
          calc
            ∑ i, (z i).toNat ≤ ∑ _i : Fin C.P.shots, 1 := by
              apply Finset.sum_le_sum
              intro i _
              cases z i <;> simp
            _ = C.P.shots := by simp
        omega⟩

theorem countProbe_eq (C : Dial V) (D : SimpleGraph V) (x y : V) (H : ℕ) :
    (C.countProbe D x y H).send (fun v => (v.val : ℝ) / C.P.shots) =
      C.P.shared C.c H C.i D x y := by
  simp only [countProbe, Paid.send_send, Settings.shared, Slots.Layout.estimateAt]
  congr 1
  funext z
  exact (meanOf_hits z).symm

theorem countProbe_with (C : Dial V) {Q : Pricing} {D : SimpleGraph V} {L : ℕ}
    (h : C.Probes Q D L) (x y : V) (q : ℕ) (hq : q ≤ L) :
    Builds Q (C.countProbe D x y (2^q)) :=
  (Builds.row (C.P.coin D C.c x y (2^q) (C.i,true))
    (h x y q hq) C.P.shots).send _

theorem countProbe_code (C : Dial V) {G D : SimpleGraph V} (hd : D ≤ G)
    (x y : V) (q : ℕ) : Builds (Shot G C.c) (C.countProbe D x y (2^q)) :=
  C.countProbe_with (C.tickets hd q).base x y q le_rfl

def scoreCounts (C : Dial V) (D : SimpleGraph V) (x y : V) (H : ℕ)
    {n : ℕ} (d : Fin n → Option D.edgeSet) :
    Paid (Fin n → Fin (C.P.shots+1)) :=
  Paid.collect n fun i =>
    match d i with
    | none => Paid.ret 0
    | some e => C.countProbe (D.deleteEdges {e.val}) x y H

theorem scoreCounts_eq (C : Dial V) (D : SimpleGraph V) (x y : V) (H : ℕ)
    {n : ℕ} (d : Fin n → Option D.edgeSet) :
    (C.scoreCounts D x y H d).send
      (fun z i => if h : i < n then ((z ⟨i,h⟩).val : ℝ) / C.P.shots else 0) =
      C.probeRow D x y H d := by
  classical
  unfold scoreCounts probeRow
  have he : (Paid.collect n (fun i => match d i with
      | none => Paid.ret 0
      | some e => C.countProbe (D.deleteEdges {e.val}) x y H)).send
      (fun z i => ((z i).val : ℝ) / C.P.shots) =
      Paid.collect n (fun i => C.examineScore D x y H (d i)) := by
    rw [Paid.collect_send _ (fun _ (v : Fin (C.P.shots+1)) => (v.val : ℝ) / C.P.shots)]
    congr 1
    funext i
    cases h : d i with
    | none => simp [examineScore, Paid.send_ret]
    | some e => simpa [h, examineScore] using C.countProbe_eq (D.deleteEdges {e.val}) x y H
  rw [← he, Paid.send_send]

def bypassCounts (C : Dial V) (D : SimpleGraph V) (K : ℕ)
    {n : ℕ} (d : Fin n → Option D.edgeSet) :
    Paid (Fin n → Fin (K+1) → Fin (C.P.shots+1)) :=
  Paid.collect n fun a => Paid.collect (K+1) fun j =>
    match d a with
    | none => Paid.ret 0
    | some e => C.countProbe (D.deleteEdges {e.val})
        ((Search.net D).tail e) ((Search.net D).head e) (2^j.val)

theorem bypassCounts_eq (C : Dial V) (D : SimpleGraph V) (K : ℕ)
    {n : ℕ} (d : Fin n → Option D.edgeSet) :
    (C.bypassCounts D K d).send
      (fun z a j => if ha : a < n then if hj : j < K+1 then
        ((z ⟨a,ha⟩ ⟨j,hj⟩).val : ℝ) / C.P.shots else 0 else 0) =
      scores C.P C.c C.i D K d := by
  classical
  unfold bypassCounts scores
  have he : (Paid.collect n (fun a => Paid.collect (K+1) (fun j =>
      match d a with
      | none => Paid.ret 0
      | some e => C.countProbe (D.deleteEdges {e.val})
          ((Search.net D).tail e) ((Search.net D).head e) (2^j.val)))).send
      (fun z a j => ((z a j).val : ℝ) / C.P.shots) =
      Paid.collect n (fun a => Paid.collect (K+1) (fun j =>
        match d a with
        | none => Paid.ret 0
        | some e => C.P.shared C.c (2^j.val) C.i (D.deleteEdges {e.val})
            ((Search.net D).tail e) ((Search.net D).head e))) := by
    rw [Paid.collect_send _ (fun _ (v : Fin (K+1) → Fin (C.P.shots+1)) j =>
      ((v j).val : ℝ) / C.P.shots)]
    congr 1
    funext a
    rw [Paid.collect_send _ (fun _ (v : Fin (C.P.shots+1)) => (v.val : ℝ) / C.P.shots)]
    congr 1
    funext j
    cases h : d a with
    | none => simp [Paid.send_ret]
    | some e =>
      simpa [h] using C.countProbe_eq (D.deleteEdges {e.val})
        ((Search.net D).tail e) ((Search.net D).head e) (2^j.val)
  have hf := congrArg (fun p : Paid (Fin n → Fin (K+1) → ℝ) =>
    p.send (fun z a j => if ha : a < n then if hj : j < K+1 then
      z ⟨a,ha⟩ ⟨j,hj⟩ else 0 else 0)) he
  simp only [Paid.send_send] at hf
  convert hf using 1

end PathPrinting.Electrical.Dial
