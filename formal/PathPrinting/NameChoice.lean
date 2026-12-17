module

public import PathPrinting.NameContact
public import PathPrinting.SharedLeaf

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open Forest Paid

variable {n : ℕ} {G D : SimpleGraph (Fin n)} {w : Bounds}

theorem Cuts.delete_numbered (c : Cuts G D) (e : Sym2 (Fin n)) :
    (c.delete e).edges = sortedEnds e :: c.edges :=
  congrArg (· :: c.edges) (namedEnds_sorted e)

theorem Reserve.along_numbered {P : Balls.Settings} (r : Reserve w G D P) (e : D.edgeSet)
    {q : ℕ} (hq : q ≤ 5*w.N) :
    (r.along e hq).cuts.edges = sortedEnds e.val :: r.cuts.edges :=
  congrArg (· :: r.cuts.edges) (Search.net_numbered D e)

namespace Dial
variable (C : Dial (Fin n)) (x y : Fin n) (R : Rules)

/-- Priority is the increasing side, even when both pass. Both tests
are still made and the second one's charge is retained. -/
theorem trySides_numbered (B : ℝ) (b : Batch) (e : D.edgeSet) :
    C.trySides D x y R B b e =
      let a := sortedEnds e.val
      (C.exam D x y R B b e a.1 a.2).seq fun u =>
        (C.exam D x y R B b e a.2 a.1).send fun v =>
          prefer (u.map fun _ => true) (v.map fun _ => false) := by
  rw [← Search.net_numbered D e]
  rfl

theorem qualify_numbered (H : ℕ) (e : D.edgeSet) :
    C.qualify D x y H R (some e) =
      let a := sortedEnds e.val
      (C.orient D x y a.1 a.2 H e).seq fun z => C.screenEnd D x y H R (e,z) := by
  rw [← Search.net_numbered D e]
  rfl

theorem bypass_numbered (K : ℕ) {b : ℕ} (d : Fin b → Option D.edgeSet) :
    C.bypassCounts D K d =
      collect b fun i => collect (K+1) fun j =>
        match d i with
        | none => ret 0
        | some e => C.countProbe (D.deleteEdges {e.val})
            (sortedEnds e.val).1 (sortedEnds e.val).2 (2^j.val) := by
  unfold bypassCounts
  congr 1
  funext i
  congr 1
  funext j
  cases d i with
  | none => rfl
  | some e => simp only [← Search.net_numbered D e]

end Dial
end PathPrinting.Electrical
