module

public import PathPrinting.PortFetch

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Dial
open SimpleGraph Forest Paid

variable {V I : Type} [Fintype V] (C : Dial V) (D : SimpleGraph V)
  (x y : V) (R : Rules) (B : ℝ) (b : Batch)

/-- Use the two pass bits in the original order, including when both
pass or both fail. The direction is relative to the sampled edge. -/
def trySides (e : D.edgeSet) : Paid (Option Bool) :=
  let u := (Search.net D).tail e
  let v := (Search.net D).head e
  (C.exam D x y R B b e u v).seq fun a =>
    (C.exam D x y R B b e v u).send fun z =>
      prefer (a.map fun _ => true) (z.map fun _ => false)

private theorem exam_reset (e : D.edgeSet) (u v : V) :
    (C.exam D x y R B b e u v).send (Option.map (fun _ => (u,v))) =
      C.exam D x y R B b e u v := by
  rw [exam,send_seq]
  congr 1
  funext a
  cases a
  · exact send_ret _ _
  · simp only [↓reduceIte,send_send]
    congr 1
    funext w
    cases w <;> rfl

theorem trySides_eq (e : D.edgeSet) :
    (C.trySides D x y R B b e).send (Option.map fun w => direction D (e,w)) =
      C.both D x y R B b e := by
  dsimp only [trySides,both]
  rw [send_seq]
  conv_rhs =>
    lhs
    rw [← C.exam_reset D x y R B b e]
  rw [seq_send]
  congr 1
  funext a
  conv_rhs =>
    lhs
    rw [← C.exam_reset D x y R B b e]
  rw [send_send,send_send]
  congr 1
  funext z
  cases a <;> cases z <;> rfl

variable (t : Finset ℕ)

def portVote (d : Fin b.count → Option (Stamped D I)) (i : Fin b.count) :
    Paid (Option (Badged D I)) :=
  if i.val ∈ t then
    match d i with
    | none => ret none
    | some z => (C.trySides D x y R B b z.1).send (Option.map z.choose)
  else ret none

/-- A proof intermediary retaining the occurrence and the chosen side. -/
def vote (d : Fin b.count → Option D.edgeSet) (i : Fin b.count) :
    Paid (Option (Contender D)) :=
  if i.val ∈ t then
    match d i with
    | none => ret none
    | some e => (C.trySides D x y R B b e).send (Option.map fun w => (e,w))
  else ret none

variable (d : Fin b.count → Option D.edgeSet)

theorem vote_eq (i : Fin b.count) :
    (C.vote D x y R B b t d i).send (Option.map (direction D)) =
      C.trial D x y R B b t d i := by
  by_cases hi : i.val ∈ t
  · cases he : d i with
    | none => simp [vote,trial,hi,he,send_ret]
    | some e =>
      simp only [vote,trial,hi,he,↓reduceIte,send_send,← C.trySides_eq D x y R B b e]
      congr 1
      funext a
      cases a <;> rfl
  · simp [vote,trial,hi,send_ret]

theorem portVote_eq (f : V → V → I) (i : Fin b.count) :
    C.portVote D x y R B b t (fun j => (d j).map (Stamped.tag f)) i =
      (C.vote D x y R B b t d i).send (Option.map (Stamped.mark f)) := by
  by_cases hi : i.val ∈ t
  · cases he : d i with
    | none => simp [vote,portVote,hi,he,send_ret]
    | some e =>
      simp only [vote,portVote,hi,he,↓reduceIte,Option.map_some,send_send]
      change (C.trySides D x y R B b e).send _ = _
      congr 1
      funext a
      cases a <;> simp [Stamped.choose_tag]
  · simp [vote,portVote,hi,send_ret]

end PathPrinting.Electrical.Dial
