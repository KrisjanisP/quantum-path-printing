module

public import PathPrinting.ShotLive
public import PathPrinting.ShotExam

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Dial
open Paid Schedule

variable {V I : Type} [Fintype V] [Fintype I] {G D : SimpleGraph V} {w : Bounds} {d k : ℕ}
  (S : Socket G I) (C : Dial V) (r : Reserve w G D C.P)
  (hl : 4+C.K+C.g ≤ 5*w.N) (hp : 0 < C.P.shots)

def fireRead (R : Rules) (m : ℕ) (s : Frame V) (z : ℝ) (h : valid (5*w.N) s.2.H) :
    FixedRead (stock S C.c w) (jumpUnits m*C.stride) (C.fire D R m s z) := by
  unfold fire guarded
  split
  · rw [jumpUnits,Nat.mul_assoc,Nat.mul_assoc (m+1),Nat.add_mul 1,Nat.add_mul 1,one_mul,h.1]
    apply FixedRead.jump
    · exact FixedRead.ask (.inl ⟨.edge C.P D r.cuts.le s.1.1 s.1.2 _ C.i,r.current h.2⟩)
        (Nat.le_mul_of_pos_left _ hp)
    · exact FixedRead.ask (.inl ⟨.flip,()⟩) (C.stride_pos hp)
    · exact fun _ v => C.coordRead S r s.1.1 s.1.2 v _ h.2
  · exact FixedRead.pure _ _ _

variable [DecidableEq V]

def testRead (R : Rules) (B : ℝ) (m n : ℕ) (x y : V) (e : D.edgeSet) (u : V)
    (row : Board.Gates C.P.shots (5*w.N) := Board.gates (Board.switches C.P.shots (5*w.N) R B))
    (he : row = Board.gates (Board.switches C.P.shots (5*w.N) R B) := by rfl) :
    FixedRead (stock S C.c w) (testUnits C.K m n*C.stride) (C.test D R B m n x y e u) :=
  C.testBy S r hl hp R B m n x y e u row he

include r hl hp in
theorem testRead_law (R : Rules) (B : ℝ) (m n : ℕ) (x y : V) (e : D.edgeSet) (u : V) :
    (C.testRead S r hl hp R B m n x y e u).job.code.flat.law =
      ticket (C.test D R B m n x y e u) (testUnits C.K m n*C.stride) :=
  FixedRead.law _

def examJob (hk : 0 < k) (x y : V) (R : Rules) (b : Batch) (hb : b.K ≤ 5*w.N)
    (i : Fin (b.K+3)) (e : D.edgeSet) (u v : V) (keys : Board.Control R) :
    Job (stock S C.c w) d k (examUnits C.K b*C.stride) (C.exam D x y R (2^i.val) b e u v) := by
  unfold exam examUnits
  rw [Nat.mul_assoc]
  let row := keys.val.row C.P.shots (5*w.N) (Board.slot hb i)
  apply ((C.testRead S r hl hp R (2^i.val) b.m b.n x y e u row (Board.Control.row_eq keys _ hb i)).amplify
    d k b.repeats b.runPrice R.rate (keys.val.amplify _) (Board.Control.amplify_eq keys _)).seq (b := 0)
  intro a
  split
  · exact (C.screenJob S hk x y u v b.K (r.current hb) _
      (keys.val.screen _) (Board.Control.screen_eq keys _)).map _
  · exact Job.pure _

end PathPrinting.Electrical.Dial
