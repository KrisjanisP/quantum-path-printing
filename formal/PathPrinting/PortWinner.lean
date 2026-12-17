module

public import PathPrinting.PortRow
public import PathPrinting.PortLight

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open Paid SimpleGraph

theorem firstPaid_map {A B : Type} (f : A → B) (n : ℕ) (p : Fin n → Paid (Option A)) :
    (collect n (fun i => (p i).send (Option.map f))).send (firstPass n) =
      ((collect n p).send (firstPass n)).send (Option.map f) := by
  rw [← collect_send,send_send,send_send]
  congr 1
  exact funext (firstPass_map f n)

namespace Dial
variable {V I : Type} [Fintype V] (C : Dial V) (D : SimpleGraph V) (x y : V)
  (R : Rules) (b : Batch)

def portLight (F : Feed V I) :=
  (C.portRow D x y F b.K b.count (b.keep R) b.drawPrice).seq fun z =>
    let bnd := Board.decode z.2.1
    (collect b.count (C.portVote D x y R bnd.2 b bnd.1 z.1)).send (firstPass b.count)

/-- This common law distinguishes failure from returning a specific
oriented occurrence, even if the accuracy or promise conditions fail. -/
def voteLight :=
  (C.orderedRow D x y b.K b.count (b.keep R) b.drawPrice).seq fun z =>
    let bnd := Board.decode z.2.1
    (collect b.count (C.vote D x y R bnd.2 b bnd.1 z.1)).send (firstPass b.count)

theorem portLight_eq {F : Feed V I} {f : V → V → I} (h : Reads F D f) :
    C.portLight D x y R b F =
      (C.voteLight D x y R b).send (Option.map (Stamped.mark f)) := by
  rw [portLight,voteLight,C.portRow_eq D x y h,seq_send,send_seq]
  congr 1
  funext z
  dsimp only
  rw [← firstPaid_map]
  congr 2
  exact funext (C.portVote_eq D x y R _ b _ z.1 f)

theorem voteLight_eq :
    (C.voteLight D x y R b).send (Option.map (direction D)) = C.countedLight D x y R b := by
  rw [voteLight,countedLight,send_seq]
  congr 1
  funext z
  dsimp only
  rw [← firstPaid_map]
  congr 2
  exact funext (C.vote_eq D x y R _ b _ z.1)

end Dial
end PathPrinting.Electrical
