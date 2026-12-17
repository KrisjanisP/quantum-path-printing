module

public import PathPrinting.CutSweep

@[expose] public section
namespace PathPrinting.Electrical.CutSweep
open Physical

variable {b k : ℕ}

def compareAt (i : Fin k) (a : Word b) :=
  [Gate.neg i] ++ (Ripple.program b (CutGate.mismatch a)).map (Gate.hit i)

theorem compareAt_run (i : Fin k) (a x : Word b) (f : Word k) (t : Bool) :
    run (compareAt i a) x (clean b k f t) =
      clean b k (Function.update f i (f i ^^ decide (x = a))) t := by
  rw [compareAt,run_append,neg_run,hit_run]
  simp only [clean,Function.update_self,Function.update_idem]
  have h := CutGate.mismatch_run a x (f i)
  simp only [Ripple.blank] at h
  rw [h]

def load (a : Fin k → Word b) (l : List (Fin k)) := l.flatMap fun i => compareAt i (a i)

theorem load_run (a : Fin k → Word b) (x : Word b) (l : List (Fin k)) (hl : l.Nodup)
    (f : Word k) (t : Bool) :
    run (load a l) x (clean b k f t) =
      clean b k (fun i => if i ∈ l then f i ^^ decide (x = a i) else f i) t := by
  induction l generalizing f with
  | nil => simp [load,run]
  | cons i l ih =>
    rw [show load a (i::l) = compareAt i (a i) ++ load a l from List.flatMap_cons,
      run_append,compareAt_run,ih hl.of_cons]
    congr 2
    funext j
    by_cases h : j = i
    · subst j
      simp [hl.notMem]
    · simp [h]

theorem load_length (a : Fin k → Word b) (l : List (Fin k)) :
    (load a l).length = l.length * (2*b+2) := by
  induction l with
  | nil => simp [load]
  | cons i l ih =>
    rw [show load a (i::l) = compareAt i (a i) ++ load a l from List.flatMap_cons,
      List.length_append,ih,List.length_cons]
    simp only [compareAt,List.length_append,List.length_cons,List.length_nil,
      List.length_map,Ripple.program_length]
    ring

/-- XOR the absence bit into the target. Duplicate constants get separate
flags. Only the comparison scratch is reused within the forward pass. -/
def program (a : Fin k → Word b) :=
  let p := load a (List.finRange k)
  p ++ combine b k ++ p.reverse

theorem program_run (a : Fin k → Word b) (x : Word b) (t : Bool) :
    run (program a) x (clean b k (zero k) t) =
      clean b k (zero k) (t ^^ decide (∀ i, x ≠ a i)) := by
  let p := load a (List.finRange k)
  let f : Word k := fun i => decide (x = a i)
  have hload (v : Bool) : run p x (clean b k (zero k) v) = clean b k f v := by
    simpa [f,p,zero] using load_run a x _ (List.nodup_finRange k) (zero k) v
  have h0 : f = (fun _ => false) ↔ ∀ i, x ≠ a i := by
    simp only [funext_iff,f,decide_eq_false_iff_not,ne_eq]
  change run (p ++ combine b k ++ p.reverse) x _ = _
  rw [run_append,run_append,hload,combine_run,Bool.decide_congr h0,← hload,reverse_run]

theorem program_length (a : Fin k → Word b) :
    (program a).length = k * (4*b+6) + 2 := by
  simp only [program,List.length_append,List.length_reverse,load_length,
    List.length_finRange,combine_length]
  ring

theorem work_card (b k : ℕ) : Fintype.card (Work b k) = 2^(b+2*k+3) := by
  simp only [Work,Word,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  rw [← pow_succ,← pow_add,← pow_add]
  congr 1
  omega

end PathPrinting.Electrical.CutSweep
