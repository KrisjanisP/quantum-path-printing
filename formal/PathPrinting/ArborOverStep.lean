module

public import PathPrinting.ArborSegment
public import PathPrinting.ArborScan
public import PathPrinting.ArborVotes

@[expose] public section
namespace PathPrinting.Dialogue.Stepper
open Forest.Arbor

variable {Ω S : Type} {r : Menu Ω} {m : ℕ}

/-- Test the indices in order and retain only the disabled set. The cost
reported by each test is discarded. Entry into a nonempty suffix issues its
first request directly; tests that halt on entry are outside the contract. -/
def overloadedFin (p : Fin m → Stepper r (ℕ × ℕ) S) (b : ℕ) :
    Stepper r (Finset (Fin m)) (Option (Fin m × S) × Finset (Fin m)) :=
  ⟨(none,∅), fun
    | (none,D) => enter p 0 D
    | (some (i,s),D) => match (p i).step s with
      | .ask j next => .ask j (fun x => (some (i,next x),D))
      | .halt a => enter p (i.val+1) (if b < a.1 then insert i D else D)⟩
where
  enter (p : Fin m → Stepper r (ℕ × ℕ) S) (j : ℕ) (D : Finset (Fin m)) :
      Instruction r (Finset (Fin m)) (Option (Fin m × S) × Finset (Fin m)) :=
    if hj : j < m then
      let i : Fin m := ⟨j,hj⟩
      match (p i).step (p i).start with
      | .ask k next => .ask k (fun x => (some (i,next x),D))
      | .halt _ => .halt D
    else .halt D

private theorem overloaded_union_cons (t : Fin m → Dialogue r (ℕ × ℕ))
    (b : ℕ) (i : Fin m) (l : List (Fin m)) (D : Finset (Fin m)) :
    (overloaded t b (i :: l)).post (fun a => D ∪ a.1) =
      (t i).bind (fun a => (overloaded t b l).post (fun z =>
        (if b < a.1 then insert i D else D) ∪ z.1)) := by
  rw [overloaded,post_bind]
  apply congrArg ((t i).bind)
  funext a
  simp only [Dialogue.post,bind_join,Dialogue.bind]
  apply congrArg ((overloaded t b l).bind)
  funext z
  by_cases ha : b < a.1 <;> simp only [ha,↓reduceIte,Finset.union_insert,Finset.insert_union]

theorem Realizes.overloadedFin {p : Fin m → Stepper r (ℕ × ℕ) S}
    {t : Fin m → Dialogue r (ℕ × ℕ)} (h : ∀ i, (p i).Realizes (t i))
    (hstart : ∀ i, ∃ k next, (p i).step (p i).start = .ask k next) (b : ℕ) :
    (overloadedFin p b).Realizes ((overloaded t b (List.finRange m)).post Prod.fst) := by
  let P := Stepper.overloadedFin p b
  have suffix (j : ℕ) (hj : j ≤ m) :
      ∀ D z, P.step z = overloadedFin.enter p j D →
        Tracks P.step z ((overloaded t b ((List.finRange m).drop j)).post
          (fun a => D ∪ a.1)) := by
    refine Nat.decreasingInduction (motive := fun j _ =>
      ∀ D z, P.step z = overloadedFin.enter p j D →
        Tracks P.step z ((overloaded t b ((List.finRange m).drop j)).post
          (fun a => D ∪ a.1))) ?_ ?_ hj
    · intro j hj ih D z hz
      let i : Fin m := ⟨j,hj⟩
      have hdrop : (List.finRange m).drop j = i :: (List.finRange m).drop (j+1) := by
        rw [List.drop_eq_getElem_cons (by simpa only [List.length_finRange] using hj),
          List.getElem_finRange]
        rfl
      rw [hdrop,overloaded_union_cons]
      have hi : Tracks P.step (some (i,(p i).start),D)
          ((t i).bind (fun a => (overloaded t b ((List.finRange m).drop (j+1))).post
            (fun v => (if b < a.1 then insert i D else D) ∪ v.1))) := by
        refine Tracks.splice (h i) (fun s => (some (i,s),D)) ?_ ?_
        · intro s k next hs
          simp only [P,Stepper.overloadedFin,hs]
        · intro s a hs
          exact ih _ _ (by simp only [P,Stepper.overloadedFin,hs,i])
      obtain ⟨k,next,hk⟩ := hstart i
      apply hi.same
      rw [hz]
      simp only [P,Stepper.overloadedFin,overloadedFin.enter,dite_eq_left hj,hk,i]
    · intro D z hz
      rw [List.drop_eq_nil_of_le (by rw [List.length_finRange]),overloaded]
      change Tracks P.step z (.stop (D ∪ ∅))
      rw [Finset.union_empty]
      exact .halt (by simpa only [overloadedFin.enter,dite_eq_right (Nat.lt_irrefl m)] using hz)
  simpa only [Stepper.Realizes,List.drop_zero,Finset.empty_union] using
    suffix 0 (Nat.zero_le m) ∅ P.start rfl

end PathPrinting.Dialogue.Stepper
