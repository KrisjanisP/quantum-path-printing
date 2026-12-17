module

public import PathPrinting.OneWrite
public import PathPrinting.Timeout

@[expose] public section
noncomputable section
namespace PathPrinting.Scribe

variable {V S : Type}

def keep (v : Option V) (w : Option Bool × List V) := (w.1,v.toList ++ w.2)

/-- On timeout retain earlier writes, including those from steps
preceding the failure. A timed-out step itself writes nothing. -/
def limited (step : Scribe V S) : ℕ → S → ℕ → Paid (Option Bool × List V)
  | 0, _, _ => Paid.ret (some false,[])
  | k+1, x, M =>
      ((step x).timeout M).bind fun z =>
        match z.1 with
        | none => PMF.pure ((none,[]),M)
        | some (.inl b) => PMF.pure ((some b,[]),z.2)
        | some (.inr (v,y)) =>
          (limited step k y (M-z.2)).map (fun w => (keep v w.1,z.2+w.2))

def observe (w : Option Bool × List V) := w.1.map (fun b => (b,w.2))

theorem observe_keep (v : Option V) (w : Option Bool × List V) :
    observe (keep v w) = (observe w).map (append v) := by
  rcases w with ⟨_ | b,w⟩ <;> rfl

theorem limited_eq (step : Scribe V S) (k : ℕ) (x : S) (M : ℕ) :
    (limited step k x M).send observe = (run step k x).timeout M := by
  induction k generalizing x M with
  | zero =>
    simp only [limited,run,Paid.send,Paid.timeout,Paid.ret,PMF.pure_map,
      Nat.zero_le,↓reduceIte]
    rfl
  | succ k ih =>
    rw [limited,run,Paid.timeout_seq,Paid.send,PMF.map_bind]
    congr 1
    funext z
    rcases z with ⟨_ | (b | ⟨v,y⟩),i⟩
    · rw [PMF.pure_map]; rfl
    · simp only [PMF.pure_map,Paid.timeout,Paid.ret,Nat.zero_le,↓reduceIte,Nat.add_zero]
      rfl
    · dsimp only
      rw [Paid.timeout_send,← ih]
      simp only [Paid.send,PMF.map_comp,Function.comp_def,observe_keep]

theorem limited_bound (step : Scribe V S) (k : ℕ) (x : S) (M : ℕ) :
    Paid.Bound (limited step k x M) M := by
  intro y hy
  have h := Paid.timeout_cap (run step k x) M
  rw [← limited_eq] at h
  exact h (observe y.1,y.2) ((PMF.mem_support_map_iff _ _ _).mpr ⟨y,hy,rfl⟩)

end PathPrinting.Scribe
