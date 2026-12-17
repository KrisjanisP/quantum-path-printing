module

public import PathPrinting.AddressTap

@[expose] public section
noncomputable section
namespace PathPrinting.Physical.Batch
variable {A X : Type} {r l d : ℕ} (B : Batch A X r l d) (home : A)

theorem lead_cost : Computes home 1 2 (fun O _ => B.lead O) :=
  routed home (fun x => B.first x.1.1) none _ (fun _ _ _ => rfl)

theorem lane_cost (i : Fin l) : Computes home 1 2 (fun O _ => B.lane O i) :=
  routed home (fun x => B.rest x.1.1 x.2.1 i) (some i) _ (fun _ _ _ => rfl)

theorem sweep_cost (is : List (Fin l)) :
    Computes home is.length (2*is.length) (fun O _ => B.sweep O is) := by
  induction is with
  | nil => exact Computes.skip home
  | cons i is ih =>
    have h := (B.lane_cost home i).then_do ih
    rw [List.length_cons,show 2*(is.length+1) = 2+2*is.length by omega,add_comm is.length]
    exact h

theorem compute_cost :
    Computes home (l+1) (2*(l+1)) (fun O _ =>
      (B.lead O).trans (B.sweep O (List.finRange l))) := by
  have h := (B.lead_cost home).then_do (B.sweep_cost home (List.finRange l))
  rw [List.length_finRange,add_comm 1,show 2+2*l = 2*(l+1) by omega] at h
  exact h

/-- Local logic may be different on the two control sectors. Query
addresses and the uncomputation sweep do not use that control. -/
theorem controlled (first : X → A) (rest : X → Word r → Fin l → A)
    (out : Bool → X → Replies r l → Word d) :
    Computes home (2*(l+1)) (4*(l+1)+1) (fun O b =>
      (Batch.mk first rest (out b)).run O) := by
  let t (b : Bool) : Batch A X r l d := ⟨first,rest,out b⟩
  have hc := (t true).compute_cost home
  have h := (hc.then_do (Computes.free home (fun b => (t b).copy))).then_do hc.inverse
  rw [show (l+1+0+(l+1)) = 2*(l+1) by omega,
    show 2*(l+1)+1+2*(l+1) = 4*(l+1)+1 by omega] at h
  have hs (O : A → Word r) (b : Bool) (is : List (Fin l)) :
      (t b).sweep O is = (t true).sweep O is := by
    induction is with
    | nil => rfl
    | cons i is ih =>
      rw [sweep,sweep,ih]
      rfl
  change Computes home _ _ (fun O b => (t b).run O)
  simp only [run,hs]
  exact h

theorem run_cost : Computes home B.calls (2*B.calls+1) (fun O _ => B.run O) := by
  rw [calls_eq,show 2*(2*(l+1)) = 4*(l+1) by omega]
  exact controlled home B.first B.rest (fun _ => B.out)

end PathPrinting.Physical.Batch
