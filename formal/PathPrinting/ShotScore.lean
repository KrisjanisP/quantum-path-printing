module

public import PathPrinting.ShotTally
public import PathPrinting.ShotFold
public import PathPrinting.ShotTables

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open Paid SimpleGraph Forest

variable {V I : Type} {G D : SimpleGraph V} {w : Bounds} {d k : ℕ}

/-- Use the same ordered pair in the local mask and the bypass probes. -/
def Reserve.along {P : Balls.Settings} (r : Reserve w G D P) (e : D.edgeSet)
    {q : ℕ} (hq : q ≤ 5*w.N) : Permit w G (D.deleteEdges {e.val}) P q where
  cuts := ⟨((Search.net D).tail e,(Search.net D).head e) :: r.cuts.edges,by
    have ht := (r.cuts.deletePair ((Search.net D).tail e,(Search.net D).head e)).spec
    simpa only [Cuts.deletePair,Search.net_ok D e] using ht⟩
  length := r.spare
  room := r.room
  height := hq

namespace Dial
variable [Fintype V] [Fintype I] (S : Socket G I) (C : Dial V)
  (r : Reserve w G D C.P) (hk : 0 < k)

def scoreJob (x y : V) (q : ℕ) (hq : q ≤ 5*w.N) {n : ℕ}
    (v : Fin n → Option D.edgeSet) :
    Job (stock S C.c w) d k 0 (C.scoreCounts D x y (2^q) v) := by
  unfold scoreCounts
  apply Job.cast (a := n*0) _ (Nat.mul_zero n)
  apply Job.collect
  intro i
  cases v i with
  | none => exact Job.pure _
  | some e => exact probeJob S C hk x y q (r.along e hq)

/-- Keep a single exponent per occurrence. All K+1 probes run, including
the default scale, so the charge is the original charge even on early hits. -/
def keysJob (K : ℕ) (hK : K ≤ 5*w.N) {n : ℕ} (v : Fin n → Option D.edgeSet) :
    Job (stock S C.c w) d k 0 ((C.bypassCounts D K v).send fun z i => Board.keyOf (z i)) := by
  unfold bypassCounts
  rw [collect_send _ (fun _ => Board.keyOf)]
  apply Job.cast (a := n*0) _ (Nat.mul_zero n)
  apply Job.collect
  intro i
  apply Job.cast (a := (K+1)*0) _ (Nat.mul_zero _)
  apply Job.foldJob (step := Board.updateKey (K := K) (m := C.P.shots)) (s := Fin.last K)
  intro j
  cases v i with
  | none => exact Job.pure _
  | some e =>
    exact probeJob S C hk ((Search.net D).tail e) ((Search.net D).head e) j.val
      (r.along e ((Nat.le_of_lt_succ j.isLt).trans hK))

def retainJob (K : ℕ) (hK : K ≤ 5*w.N) {n : ℕ} (v : Fin n → Option D.edgeSet) (b : ℕ) :
    Job (stock S C.c w) d k 0 ((C.bypassCounts D K v).send (Board.retainCounts v b)) :=
  ((keysJob S C r hk K hK v).map (Board.keepBook v b)).same (by
    rw [send_send]
    apply congrArg ((C.bypassCounts D K v).send)
    exact funext fun a => (Board.keepBook_eq v b _).trans (Board.keepKeys_eq v b a))

include r hk in
theorem retainJob_law (K : ℕ) (hK : K ≤ 5*w.N) {n : ℕ} (v : Fin n → Option D.edgeSet)
    (b t e : ℕ) (ht : t ≤ e) :
    ((retainJob S C r hk (d := d) K hK v b).code.run t e).law =
      (stretch k ((C.bypassCounts D K v).send (Board.retainCounts v b))).timeout (e-t) :=
  Job.run_law _ _ _ ht

end Dial
end PathPrinting.Electrical
