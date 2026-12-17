module

public import PathPrinting.DirectScript

@[expose] public section
namespace PathPrinting.Physical

variable {A X : Type} [DecidableEq A] {r l d : ℕ}

def numericTap (home : A) (pick : Tape X r l d → A) :
    Equiv.Perm (Attached A X r l d) :=
  involutionPerm (fun z => (z.1, Equiv.swap home (pick z.1) z.2))
    (by intro z; simp)

theorem numericTap_eq (home : A) (pick : Tape X r l d → A) :
    numericTap home pick = routeTap home pick := by
  apply Equiv.ext
  intro z
  change (z.1, @Equiv.swap A _ home (pick z.1) z.2) =
    (z.1, @Equiv.swap A (Classical.decEq A) home (pick z.1) z.2)
  have h : @Equiv.swap A (inferInstance : DecidableEq A) =
      @Equiv.swap A (Classical.decEq A) :=
    congrArg (fun inst => @Equiv.swap A inst) (Subsingleton.elim _ _)
  rw [h]

def numericTapScript (home : A) (pick : Tape X r l d → A) (i : Option (Fin l)) :
    Script A X r l d :=
  [.localOp (fun _ => numericTap home pick), .call i, .localOp (fun _ => numericTap home pick)]

theorem numericTapScript_eq (home : A) (pick : Tape X r l d → A) (i : Option (Fin l)) :
    numericTapScript home pick i = Script.tap home pick i := by
  simp only [numericTapScript, Script.tap, numericTap_eq]

def Batch.routedSweep (home : A) (rest : X → Word r → Fin l → A) :
    List (Fin l) → Script A X r l d
  | [] => []
  | i :: is => numericTapScript home (fun x => rest x.1.1 x.2.1 i) (some i) ++
      routedSweep home rest is

theorem Batch.routedSweep_eq (B : Batch A X r l d) (home : A) (is : List (Fin l)) :
    routedSweep (d := d) home B.rest is = B.sweepScript home is := by
  induction is with
  | nil => rfl
  | cons i is ih => simp only [routedSweep, sweepScript, laneScript, numericTapScript_eq, ih]

def Batch.routedScript (home : A) (first : X → A) (rest : X → Word r → Fin l → A)
    (out : Bool → X → Replies r l → Word d) : Script A X r l d :=
  let c := numericTapScript home (fun x => first x.1.1) none ++
    routedSweep (d := d) home rest (List.finRange l)
  c ++ Script.free (fun b => (Batch.mk first rest (out b)).copy) ++ Script.inverse c

theorem Batch.routedScript_eq (home : A) (first : X → A)
    (rest : X → Word r → Fin l → A) (out : Bool → X → Replies r l → Word d) :
    routedScript home first rest out = controlledScript home first rest out := by
  simp only [routedScript, controlledScript, numericTapScript_eq, computeScript, leadScript]
  rw [routedSweep_eq (Batch.mk first rest (out true)) home (List.finRange l)]

end PathPrinting.Physical
