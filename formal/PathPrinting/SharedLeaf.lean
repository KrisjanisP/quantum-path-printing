module

public import PathPrinting.ShotTest
public import PathPrinting.ShotVote
public import PathPrinting.ShotPanel
public import PathPrinting.SortPanel

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open Paid SimpleGraph Schedule

variable {V I : Type} [Fintype V] [Fintype I] {G D : SimpleGraph V} {d k : ℕ}
  {w : Bounds} (S : Socket G I)

namespace Dial
variable (C : Dial V) (r : Reserve w G D C.P) (hp : 0 < C.P.shots)
  (hk : 0 < k) {x y : V} (hne : x ≠ y)

def pickupJob (q fee : ℕ) (hq : q ≤ 5*w.N) : Job (stock S C.c w) d k C.stride
    (C.pickUp D x y S.feed (2^q) fee) :=
  Job.read (Sum.inr (SlotOp.sample D C rfl x y hne q (r.current hq)))
    (Nat.le_mul_of_pos_left _ hp) fee

def rowJob (q n keep fee : ℕ) (hq : q ≤ 5*w.N) : Job (stock S C.c w) d k (n*C.stride)
    (C.portRow D x y S.feed q n keep fee) := by
  unfold portRow
  apply Job.seq (b := 0)
  · exact Job.collect n fun _ => pickupJob S C r hp hne q fee hq
  intro draws
  exact ((C.retainJob S r hk q hq (fun i => (draws i).map Prod.fst) keep).map
    (Prod.mk draws)).same (send_send _ _ _)

/-- Project directly to the indexed voting panel. The retained list in
the reference distribution is never decoded by the job. -/
def panelJob (q n keep fee : ℕ) (hq : q ≤ 5*w.N) : Job (stock S C.c w) d k (n*C.stride)
    ((C.portRow D x y S.feed q n keep fee).send (Board.voters q)) := by
  rw [portRow,send_seq]
  apply Job.seq (b := 0)
  · exact Job.collect n fun _ => pickupJob S C r hp hne q fee hq
  intro draws
  let v := fun i => (draws i).map Prod.fst
  exact ((C.keysJob S r hk q hq v).map (Board.panel draws keep)).same (by
    rw [send_send,send_send]
    exact congrArg ((C.bypassCounts D q v).send) (funext (Board.panel_counts draws keep)))

include r hp hk hne in
theorem panelJob_law (q n keep fee : ℕ) (hq : q ≤ 5*w.N) :
    (C.panelJob S r hp hk hne q n keep fee hq (d := d)).code.flat.law =
      ((C.portRow D x y S.feed q n keep fee).send (Board.voters q)).map
        (fun z => (z.1,n*C.stride+k*z.2)) :=
  (C.panelJob S r hp hk hne q n keep fee hq (d := d)).correct

def cutJob (R : Rules) (b : Batch) (hb : b.K ≤ 5*w.N) (keys : Board.Control R) :
    Job (stock S C.c w) d k (b.count*C.stride)
    (C.portCut D x y S.feed R b) := by
  unfold portCut
  apply Job.seq (b := 0)
  · exact Job.collect b.count fun _ => pickupJob S C r hp hne b.K b.drawPrice hb
  intro draws
  let v := fun i => (draws i).map Prod.fst
  exact ((C.scoreJob S r hk x y b.K hb v).map (Board.rankBook v (keys.val.keep b.count))).same
    (by rw [Board.Control.keep_eq keys b]
        exact congrArg ((C.scoreCounts D x y (2^b.K) v).send) (funext (Board.rankBook_eq v (b.keep R))))

variable [DecidableEq V]

def entryJob (R : Rules) (b : Batch) (hb : 4+b.K ≤ 5*w.N) (L v : ℕ) (keys : Board.Control R) :
    Job (stock S C.c w) d k C.stride (C.portEntry D x y R b S.feed L v) := by
  have hq : b.K ≤ 5*w.N := by omega
  unfold portEntry
  apply Job.seq (b := 0)
  · apply (pickupJob S C r hp hne b.K b.drawPrice hq).seq (b := 0)
    rintro (_|z)
    · exact Job.pure _
    · exact (C.probeJob S hk x y b.K (r.along z.1 hq)).map _
  rintro (_|z)
  · exact Job.pure _
  · exact (C.qualifyJob S r hk x y b.K hb R z.1
      (keys.val.screen _) (Board.Control.screen_eq keys _)).map _

def voteJob (hl : 4+C.K+C.g ≤ 5*w.N) (x y : V) (R : Rules) (b : Batch)
    (hb : b.K ≤ 5*w.N) (j : Fin (b.K+3)) (t : Finset ℕ)
    (v : Fin b.count → Option (Stamped D I)) (keys : Board.Control R) (i : Fin b.count) :
    Job (stock S C.c w) d k (2*examUnits C.K b*C.stride) (C.portVote D x y R (2^j.val) b t v i) := by
  unfold portVote
  split
  · cases h : v i with
    | none => exact Job.pure _
    | some z =>
      apply Job.map
      unfold trySides
      rw [two_mul,Nat.add_mul]
      apply Job.seq
      · exact C.examJob S r hl hp hk x y R b hb j z.1 _ _ keys
      intro a
      exact (C.examJob S r hl hp hk x y R b hb j z.1 _ _ keys).map _
  · exact Job.pure _

def lightJob (R : Rules) (b : Batch) (hl : 4+C.K+C.g ≤ 5*w.N) (hb : b.K ≤ 5*w.N)
    (keys : Board.Control R := Board.Control.standard R) :
    Job (stock S C.c w) d k (lightUnits C.K b*C.stride) (C.portLight D x y R b S.feed) := by
  rw [lightUnits,Nat.add_mul,Nat.mul_assoc b.count (2*_)]
  rw [← C.panel_light D x y R b S.feed,← Board.Control.keep_eq keys b]
  apply (panelJob S C r hp hk hne b.K b.count (keys.val.keep b.count) b.drawPrice hb).seq
  intro z
  exact firstJob b.count (voteJob S C r hp hk hl x y R b hb z.2
    (Finset.range b.count) z.1 keys)

include r hp hk hne in
theorem lightJob_law (R : Rules) (b : Batch) (hl : 4+C.K+C.g ≤ 5*w.N) (hb : b.K ≤ 5*w.N) :
    (C.lightJob S r hp hk hne R b hl hb (d := d)).code.flat.law =
      (C.portLight D x y R b S.feed).map (fun z => (z.1,lightUnits C.K b*C.stride+k*z.2)) :=
  (C.lightJob S r hp hk hne R b hl hb (d := d)).correct

end Dial
end PathPrinting.Electrical
