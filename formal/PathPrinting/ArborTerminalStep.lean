module

public import PathPrinting.ArborCascade
public import PathPrinting.ArborCountProbe

@[expose] public section
namespace PathPrinting.Dialogue.Stepper

variable {Ω S : Type} {q : Menu Ω} {m : ℕ}

/-- Try the indices in order. Only the current index and its suspended
test state cross a reply boundary. Entry into the next test issues its
first ask directly. A test that halts on entry is outside the contract. -/
def throughFin (p : Fin m → Stepper q Bool S) :
    Stepper q (Option (Fin m)) (Option (Fin m × S)) :=
  ⟨none, fun
    | none => enter p 0
    | some (i,s) => match (p i).step s with
      | .ask j next => .ask j (fun x => some (i,next x))
      | .halt true => .halt (some i)
      | .halt false => enter p (i.val+1)⟩
where
  enter (p : Fin m → Stepper q Bool S) (j : ℕ) :
      Instruction q (Option (Fin m)) (Option (Fin m × S)) :=
    if hj : j < m then
      let i : Fin m := ⟨j,hj⟩
      match (p i).step (p i).start with
      | .ask k next => .ask k (fun x => some (i,next x))
      | .halt _ => .halt none
    else .halt none

theorem Realizes.throughFin {p : Fin m → Stepper q Bool S} {t : Fin m → Dialogue q Bool}
    (h : ∀ i, (p i).Realizes (t i))
    (hstart : ∀ i, ∃ k next, (p i).step (p i).start = .ask k next) :
    (throughFin p).Realizes (through t (List.finRange m)) := by
  let P := Stepper.throughFin p
  have suffix (j : ℕ) (hj : j ≤ m) :
      ∀ z, P.step z = throughFin.enter p j →
        Tracks P.step z (through t ((List.finRange m).drop j)) := by
    refine Nat.decreasingInduction (motive := fun j _ =>
      ∀ z, P.step z = throughFin.enter p j →
        Tracks P.step z (through t ((List.finRange m).drop j))) ?_ ?_ hj
    · intro j hj ih z hz
      let i : Fin m := ⟨j,hj⟩
      have hdrop : (List.finRange m).drop j = i :: (List.finRange m).drop (j+1) := by
        rw [List.drop_eq_getElem_cons (by simpa only [List.length_finRange] using hj),
          List.getElem_finRange]
        rfl
      rw [hdrop,through]
      have hi : Tracks P.step (some (i,(p i).start))
          ((t i).bind fun b => if b then .stop (some i)
            else through t ((List.finRange m).drop (j+1))) := by
        refine Tracks.splice (h i) (fun s => some (i,s)) ?_ ?_
        · intro s k next hs
          simp only [P,Stepper.throughFin,hs]
        · intro s b hs
          cases b
          · exact ih _ (by simp only [P,Stepper.throughFin,hs,i])
          · exact .halt (by simp only [P,Stepper.throughFin,hs])
      obtain ⟨k,next,hk⟩ := hstart i
      apply hi.same
      rw [hz]
      simp only [P,Stepper.throughFin,throughFin.enter,dite_eq_left hj,hk,i]
    · intro z hz
      rw [List.drop_eq_nil_of_le (by rw [List.length_finRange]),through]
      exact .halt (by simpa only [throughFin.enter,dite_eq_right (Nat.lt_irrefl m)] using hz)
  simpa only [Stepper.Realizes,List.drop_zero] using suffix 0 (Nat.zero_le m) P.start rfl

end PathPrinting.Dialogue.Stepper

namespace PathPrinting.Forest.Terminal
open Dialogue Schedule

/-- The counted menu in executable form: only the finite code and the
address price are used, not the decoder's interpretation into reals. -/
def countStepMenu (I : Type) (J n : ℕ) : Menu Empty :=
  ⟨I × Index J, fun _ => Fin (n+1), fun _ x => Empty.elim x,
    fun u => n * steps (tick u.2.1.val) 10⟩

variable {I : Type} (J n : ℕ)

def countCalBitStep (i : I) (j : Fin (J+1)) :
    Stepper (counts I J n).menu Bool (Option (Fin (n+1))) :=
  (Stepper.read (countStepMenu I J n) (i,j,false)).map (fun h => Arbor.calBitCounts n h.val)

theorem countCalBitStep_realizes (i : I) (j : Fin (J+1)) :
    (countCalBitStep J n i j).Realizes (countCalBit J n i j) :=
  (Stepper.read_realizes _ _).map _

abbrev CountReadState (J n : ℕ) :=
  Option (Fin (J+1) × Option (Fin (n+1))) × Option (Option (Fin (n+1)))

def countReadAtStep (i : I) (accept : ℕ → ℕ → Bool) :
    Stepper (counts I J n).menu Bool (CountReadState J n) :=
  let q := countStepMenu I J n
  (Stepper.throughFin (q := q) (countCalBitStep J n i)).bind (q := q) fun
    | none => Stepper.done (q := q) none false
    | some j => (Stepper.read q (i,j,true)).map (fun h => accept n h.val)

theorem countReadAtStep_realizes (i : I) (accept : ℕ → ℕ → Bool) :
    (countReadAtStep J n i accept).Realizes (countReadAt J n i accept) := by
  unfold countReadAtStep countReadAt
  refine (Stepper.Realizes.throughFin (countCalBitStep_realizes J n i) ?_).bind ?_
  · intro j
    exact ⟨(i,j,false),some,rfl⟩
  · intro o
    cases o with
    | none => exact Stepper.done_realizes _ _
    | some j => exact (Stepper.read_realizes _ _).map _

def countRootScanStep : Stepper (counts (Fin 1) J n).menu (Fin 1 → Bool) (CountReadState J n) :=
  (countReadAtStep J n (0 : Fin 1) Arbor.rootBitCounts).map
    (q := countStepMenu (Fin 1) J n) (fun b _ => b)

theorem countRootScanStep_realizes :
    (countRootScanStep J n).Realizes (countRootScan J n) :=
  (countReadAtStep_realizes J n _ _).map _

abbrev CountScaleState (K J n : ℕ) := Option (Scales K × CountReadState J n)

def countScaleScanStep (K J n : ℕ) :
    Stepper (counts (Scales K) J n).menu ℕ (CountScaleState K J n) :=
  let q := countStepMenu (Scales K) J n
  (Stepper.throughFin (q := q) (fun i => countReadAtStep J n i Arbor.halfBitCounts)).map
    (q := q) (fun o => 2 * 2^(o.getD (Fin.last (scaleCap K))).val)

theorem countScaleScanStep_realizes (K J n : ℕ) :
    (countScaleScanStep K J n).Realizes (countScaleScan K J n) := by
  unfold countScaleScanStep countScaleScan
  refine (Stepper.Realizes.throughFin (fun i => countReadAtStep_realizes J n i _) ?_).map _
  intro i
  exact ⟨(i,0,false), (fun h => (some (0,some h),none)), rfl⟩

end PathPrinting.Forest.Terminal
