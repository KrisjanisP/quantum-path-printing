module

public import PathPrinting.ArborWalkCount
public import PathPrinting.ArborOverStep
public import PathPrinting.ArborLocal

@[expose] public section
namespace PathPrinting.Forest.Arbor
open Dialogue

private theorem tally_project_post {Ω X Y : Type} {q : Menu Ω} (d : Decoder q)
    (t : Dialogue q X) (f : X → Y) : d.project (t.post f) = (d.project t).post f := by
  rw [Dialogue.post, d.project_bind]
  rfl

private theorem tally_project_overloaded {Ω I : Type} [DecidableEq I] {q : Menu Ω}
    (d : Decoder q) (t : I → Dialogue q (ℕ × ℕ)) (b : ℕ) (l : List I) :
    d.project (overloaded t b l) = overloaded (fun i => d.project (t i)) b l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [overloaded,Decoder.project_bind,tally_project_post,ih]

abbrev TallyState (V : Type) [Fintype V] (a : ℕ) :=
  let B := (2^baseLog (Fintype.card V))^16
  (Option (Fin (rows V a) × Fin (B+1+1) × Option V) × Finset (Fin (rows V a))) ×
    Option (Fin (rows V a * B+1) × Option V)

variable {V : Type} [Fintype V] {a : ℕ}

/-- First find the overloaded rows, then count with those rows and the
previously marked rows disabled. The setup is needed only by the spec. -/
def tallyStep (d : Decoder (alphabet V a)) (_b : Setup V) (T : ℕ) (z : Symbol V a)
    (s : Frames V a) (A : Dates V a) (x y : V) :
    Stepper d.menu (Dates V a × ℕ) (TallyState V a) :=
  let u := Site.mk T z A s.length x
  let B : ℕ := (2^baseLog (Fintype.card V))^16
  let p := fun j : Fin (rows V a) =>
    Stepper.walkCount d (fun v w => .edge u (.one j) v w) (fun _ _ r => r) y (B+1) x
  (Stepper.overloadedFin (r := d.menu) p B).bind (q := d.menu) fun E =>
    let D := marked A s.length ∪ E
    (Stepper.walkCount d (fun v w => .edge u (.batch D) v w)
      (fun _ _ r => r) y (rows V a * B) x).map (q := d.menu)
      (fun r => (mark A s.length D, 1+r.1))
where
  marked {L : ℕ} (A : Fin L → ℕ) (i : ℕ) : Finset (Fin L) :=
    Finset.univ.filter (fun j => (if A j ≤ i then A j else 0) ≠ 0)
  mark {L : ℕ} (A : Fin L → ℕ) (i : ℕ) (D : Finset (Fin L)) : Fin L → ℕ :=
    fun j => if A j = 0 ∧ j ∈ D then i+1 else A j

private theorem tally_marked_eq (b : Setup V) (T : ℕ) (A : Dates V a) (i : ℕ) :
    tallyStep.marked A i = (shape b.s T a).marked A i := rfl

private theorem tally_mark_eq (b : Setup V) (T : ℕ) (A : Dates V a) (i : ℕ)
    (D : Finset (Fin (rows V a))) :
    tallyStep.mark A i D = (shape b.s T a).mark A i D := by
  funext j
  unfold tallyStep.mark CutPlan.mark
  by_cases h : A j = 0 ∧ j ∈ D
  · exact (ite_eq_left h).trans (ite_eq_left h).symm
  · exact (ite_eq_right h).trans (ite_eq_right h).symm

theorem tallyStep_realizes (d : Decoder (alphabet V a)) (b : Setup V) (T : ℕ)
    (z : Symbol V a) (s : Frames V a) (A : Dates V a) (x y : V) :
    (tallyStep d b T z s A x y).Realizes (d.project (tally b T z s A x y)) := by
  let u := Site.mk T z A s.length x
  let B : ℕ := (2^baseLog (Fintype.card V))^16
  let L := rows V a
  let single (j : Fin L) (v w : V) := ask (.edge u (.one j) v w)
  let joint (D : Finset (Fin L)) (v w : V) := ask (.edge u (.batch D) v w)
  let k (E : Finset (Fin L)) : Dialogue d.menu (Dates V a × ℕ) :=
    let D := (shape b.s T a).marked A s.length ∪ E
    (d.project (count (joint D) y (L*B) x)).post
      (fun r => ((shape b.s T a).mark A s.length D, 1+r.1))
  have target :
      d.project (tally b T z s A x y) =
        ((overloaded (fun j => d.project (count (single j) y (B+1) x)) B
          (List.finRange L)).post Prod.fst).bind k := by
    change d.project ((overloaded (fun j => count (single j) y (B+1) x) B
      (List.finRange L)).bind (fun r =>
        let D := (shape b.s T a).marked A s.length ∪ r.1
        (count (joint D) y (L*B) x).post
          (fun v => ((shape b.s T a).mark A s.length D, 1+v.1)))) = _
    rw [d.project_bind,tally_project_overloaded,bind_post]
    simp only [tally_project_post,k]
    rfl
  rw [target]
  unfold tallyStep
  refine (Stepper.Realizes.overloadedFin (fun j => ?_) (fun j => ?_) B).bind (k := k) ?_
  · exact Stepper.walkCount_realizes d _ _ y (B+1) x
  · simp only [Stepper.walkCount,Fin.val_zero,Nat.zero_lt_succ]
    exact ⟨_,_,rfl⟩
  · intro E
    dsimp only [k]
    rw [tally_marked_eq (a := a) b T A s.length,tally_mark_eq (a := a) b T A s.length]
    exact (Stepper.walkCount_realizes d _ _ y (L*B) x).map _

end PathPrinting.Forest.Arbor
