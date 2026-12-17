module

public import PathPrinting.ArborRankStep
public import PathPrinting.ArborTerminalStep
public import PathPrinting.ArborCountTag

@[expose] public section
namespace PathPrinting.Dialogue

variable {Ω A B S : Type} {q : Menu Ω} {m : ℕ}

/-- Try the listed tests in order, returning the first successful result. -/
def firstFound (t : Fin m → Dialogue q (Option A)) (f : Fin m → A → B) :
    List (Fin m) → Dialogue q (Option B)
  | [] => .stop none
  | i :: l => (t i).bind fun
    | none => firstFound t f l
    | some x => .stop (some (f i x))

namespace Stepper

/-- Try each index in order without an extra turn between tests. A test
that halts on entry is outside the realization contract. -/
def firstFound (p : Fin m → Stepper q (Option A) S) (f : Fin m → A → B) :
    Stepper q (Option B) (Option (Fin m × S)) :=
  ⟨none,fun
    | none => enter p 0
    | some (i,s) => match (p i).step s with
      | .ask j next => .ask j (fun x => some (i,next x))
      | .halt (some x) => .halt (some (f i x))
      | .halt none => enter p (i.val+1)⟩
where
  enter (p : Fin m → Stepper q (Option A) S) (j : ℕ) :
      Instruction q (Option B) (Option (Fin m × S)) :=
    if hj : j < m then
      let i : Fin m := ⟨j,hj⟩
      match (p i).step (p i).start with
      | .ask k next => .ask k (fun x => some (i,next x))
      | .halt _ => .halt none
    else .halt none

theorem Realizes.firstFound {p : Fin m → Stepper q (Option A) S}
    {t : Fin m → Dialogue q (Option A)} (h : ∀ i, (p i).Realizes (t i))
    (hstart : ∀ i, ∃ k next, (p i).step (p i).start = .ask k next)
    (f : Fin m → A → B) :
    (Stepper.firstFound p f).Realizes (Dialogue.firstFound t f (List.finRange m)) := by
  let P := Stepper.firstFound p f
  have suffix (j : ℕ) (hj : j ≤ m) :
      ∀ z, P.step z = firstFound.enter (B := B) p j →
        Tracks P.step z (Dialogue.firstFound t f ((List.finRange m).drop j)) := by
    refine Nat.decreasingInduction (motive := fun j _ =>
      ∀ z, P.step z = firstFound.enter (B := B) p j →
        Tracks P.step z (Dialogue.firstFound t f ((List.finRange m).drop j))) ?_ ?_ hj
    · intro j hj ih z hz
      let i : Fin m := ⟨j,hj⟩
      have hdrop : (List.finRange m).drop j = i :: (List.finRange m).drop (j+1) := by
        rw [List.drop_eq_getElem_cons (by simpa only [List.length_finRange] using hj),
          List.getElem_finRange]
        rfl
      rw [hdrop,Dialogue.firstFound]
      have hi : Tracks P.step (some (i,(p i).start))
          ((t i).bind fun
            | none => Dialogue.firstFound t f ((List.finRange m).drop (j+1))
            | some x => .stop (some (f i x))) := by
        refine Tracks.splice (h i) (fun s => some (i,s)) ?_ ?_
        · intro s k next hs
          simp only [P,Stepper.firstFound,hs]
        · intro s o hs
          cases o with
          | none => exact ih _ (by simp only [P,Stepper.firstFound,hs,i])
          | some x => exact .halt (by simp only [P,Stepper.firstFound,hs])
      obtain ⟨k,next,hk⟩ := hstart i
      apply hi.same
      rw [hz]
      simp only [P,Stepper.firstFound,firstFound.enter,dite_eq_left hj,hk,i]
    · intro z hz
      rw [List.drop_eq_nil_of_le (by rw [List.length_finRange]),Dialogue.firstFound]
      exact .halt (by simpa only [firstFound.enter,dite_eq_right (Nat.lt_irrefl m)] using hz)
  simpa only [Stepper.Realizes,List.drop_zero] using suffix 0 (Nat.zero_le m) P.start rfl

end Stepper
end PathPrinting.Dialogue

namespace PathPrinting.Forest.Search

open Dialogue Direction

variable {V : Type} {G : SimpleGraph V} (Q : Search G) {r L : ℕ} (U D n : ℕ) (i : Fin L)

abbrev CountCheckRankState (r : ℕ) :=
  Q.CountLabelScanState r × Option (Q.CountLabelScanState r)

def countCheckRankStepper (k : Fin (2^r)) :
    Stepper (Q.countLabelMenu r n (TagId r L)) (RankReply r) (Q.CountCheckRankState r) :=
  (Q.countLabelScanStepper r n ((i,.inr (.inl k)) : TagId r L)).bind fun
    | none => Stepper.done ((0,false),none) none
    | some b =>
      (Q.countLabelScanStepper r n ((i,.inr (.inr (k,b))) : TagId r L)).map
        (fun z => if z = none then some k else none)

theorem countCheckRankStepper_realizes (k : Fin (2^r)) :
    (Q.countCheckRankStepper n i k).Realizes (Q.countCheckRank n i k) := by
  rw [countCheckRankStepper,countCheckRank]
  refine (Q.countLabelScanStepper_realizes r n _).bind ?_
  intro z
  cases z with
  | none => exact Stepper.done_realizes _ _
  | some b => exact (Q.countLabelScanStepper_realizes r n _).map _

abbrev CountPositionState (r : ℕ) :=
  Q.CountLabelScanState r × Option (Q.CountCheckRankState r)

def countPositionStepper (r : ℕ) :
    Stepper (Q.countLabelMenu r n (TagId r L)) (RankReply r) (Q.CountPositionState r) :=
  (Q.countLabelScanStepper r n ((i,.inl ()) : TagId r L)).bind fun
    | none => Stepper.done (((0,false),none),none) none
    | some k =>
      if k.val*D^2 ≤ 16*1024^2*U^2 then Q.countCheckRankStepper n i k
      else Stepper.done (((0,false),none),none) none

theorem countPositionStepper_realizes (r : ℕ) :
    (Q.countPositionStepper U D n i r).Realizes (Q.countPosition U D n i r) := by
  rw [countPositionStepper,countPosition]
  refine (Q.countLabelScanStepper_realizes r n _).bind ?_
  intro z
  cases z with
  | none => exact Stepper.done_realizes _ _
  | some k =>
    change Stepper.Realizes _
      (if k.val*D^2 ≤ 16*1024^2*U^2 then Q.countCheckRank n i k else .stop none)
    by_cases hk : k.val*D^2 ≤ 16*1024^2*U^2
    · simp only [ite_eq_left hk]
      exact Q.countCheckRankStepper_realizes n i k
    · simp only [ite_eq_right hk]
      exact Stepper.done_realizes _ _

theorem countPositionStepper_start_ask (r : ℕ) :
    ∃ next, (Q.countPositionStepper U D n i r).step (Q.countPositionStepper U D n i r).start =
      .ask ((i,.inl ()),.inl (0,false)) next :=
  ⟨_,rfl⟩

theorem countList_eq_firstFound (j : Fin (r+1)) (l : List (Fin L)) :
    Q.countList U D n j l =
      Dialogue.firstFound (fun p => Q.countPosition U D n p r) (fun p => toCode p j) l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [countList,Dialogue.firstFound]
    apply congrArg (Dialogue.bind (Q.countPosition U D n p r))
    funext z
    cases z with
    | none => exact ih
    | some k => rfl

abbrev CountCodeState (r L : ℕ) := Option (Fin L × Q.CountPositionState r)

def countCodeStepper (j : Fin (r+1)) (L : ℕ) :
    Stepper (Q.countLabelMenu r n (TagId r L)) (Option (Code r L)) (Q.CountCodeState r L) :=
  Stepper.firstFound (fun p => Q.countPositionStepper U D n p r) (fun p => toCode p j)

theorem countCodeStepper_realizes (j : Fin (r+1)) (L : ℕ) :
    (Q.countCodeStepper U D n j L).Realizes (Q.countCode U D n j L) := by
  rw [countCodeStepper,countCode,countList_eq_firstFound]
  exact Stepper.Realizes.firstFound (fun p => Q.countPositionStepper_realizes U D n p r)
    (fun p => by
      obtain ⟨next,h⟩ := Q.countPositionStepper_start_ask U D n p r
      exact ⟨_,next,h⟩) _

end PathPrinting.Forest.Search
