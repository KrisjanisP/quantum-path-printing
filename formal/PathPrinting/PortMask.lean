module

public import PathPrinting.FrameData
public import PathPrinting.OracleAdapter

@[expose] public section
namespace PathPrinting.Electrical.Spool

variable {V I : Type} [DecidableEq V]

def retain (keep : V → V → Bool) (l : List (Frame V I)) (x y : V) :=
  keep x y && l.all (fun r => decide (s(x,y) ≠ key r.edge))

theorem keep_delete {G D : SimpleGraph V} {keep : V → V → Bool}
    (h : Physical.Adapter.Keeps G D keep) (e : Sym2 V) :
    Physical.Adapter.Keeps G (D.deleteEdges {e})
      (fun x y => keep x y && decide (s(x,y) ≠ e)) := by
  intro x y hg
  simp [h x y hg]

theorem keep_stack {G D : SimpleGraph V} {keep : V → V → Bool}
    (h : Physical.Adapter.Keeps G D keep) (l : List (Frame V I)) :
    Physical.Adapter.Keeps G (graph D l) (retain keep l) := by
  induction l with
  | nil =>
    intro x y hg
    simpa [retain, graph] using h x y hg
  | cons f l ih =>
    intro x y hg
    simpa [retain, graph, Bool.and_assoc, Bool.and_comm, Bool.and_left_comm] using
      (keep_delete ih (key f.edge) x y hg)

theorem access_retain (a : Fetch V I) (l : List (Frame V I)) (x : V) (i : I) :
    access a l x i =
      (a x i).bind (fun y => if retain (fun _ _ => true) l x y then some y else none) := by
  induction l with
  | nil => simp [access, retain]
  | cons f l ih =>
    simp only [access, Runner.remove, filteredFetch, ih]
    cases a x i with
    | none => simp
    | some y =>
      simp only [Option.bind_some, retain, Bool.true_and, List.all_cons,
        Bool.and_eq_true, decide_eq_true_eq]
      split <;> simp_all

end PathPrinting.Electrical.Spool
