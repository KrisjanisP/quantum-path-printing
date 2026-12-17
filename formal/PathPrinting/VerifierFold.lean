module

public import PathPrinting.WriteDeadline

@[expose] public section
noncomputable section
namespace PathPrinting.Scribe

variable {V S B : Type}

def consume (step : Scribe V S) (update : B → V → B) :
    ℕ → S → ℕ → B → Paid (Option B)
  | 0, _, _, _ => Paid.ret none
  | k+1, x, m, q =>
      ((step x).timeout m).bind fun z =>
        match z.1 with
        | none => PMF.pure (none,m)
        | some (.inl b) => PMF.pure (if b then some q else none,z.2)
        | some (.inr (v,y)) =>
          (consume step update k y (m-z.2) (v.toList.foldl update q)).map
            (fun w => (w.1,z.2+w.2))

theorem consume_eq (step : Scribe V S) (update : B → V → B)
    (k : ℕ) (x : S) (m : ℕ) (q : B) :
    step.consume update k x m q =
      (step.limited k x m).send
        (fun w => if w.1 = some true then some (w.2.foldl update q) else none) := by
  induction k generalizing x m q with
  | zero => simp [consume, limited, Paid.send, Paid.ret, PMF.pure_map]
  | succ k ih =>
    rw [consume, limited, Paid.send, PMF.map_bind]
    congr 1
    funext z
    rcases z with ⟨_ | (b | ⟨v,y⟩),i⟩
    · simp [PMF.pure_map]
    · cases b <;> simp [PMF.pure_map]
    · dsimp only
      rw [ih]
      simp only [Paid.send, PMF.map_comp, Function.comp_def, keep, List.foldl_append]

theorem consume_bound (step : Scribe V S) (update : B → V → B)
    (k : ℕ) (x : S) (m : ℕ) (q : B) :
    Paid.Bound (step.consume update k x m q) m := by
  rw [consume_eq]
  intro y hy
  obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
  exact limited_bound step k x m z hz

end PathPrinting.Scribe
