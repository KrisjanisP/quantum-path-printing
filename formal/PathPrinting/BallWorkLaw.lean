module

public import PathPrinting.BallObservation

@[expose] public section
noncomputable section
namespace PathPrinting.Observer

variable {V S : Type} {P : Pricing} (D : Observer P) (t : Scribe.Timed P V S)

def execute : ℕ → S → ℕ → Log (Option Bool × List V)
  | 0, _, _ => Paid.ret ((some false,[]),0,0)
  | k+1, x, m => (D.watch (t x m)).bind fun z =>
      match z.1.1 with
      | none => PMF.pure (((none,[]),z.1.2.1,z.1.2.2),m)
      | some (.inl b) => PMF.pure (((some b,[]),z.1.2.1,z.1.2.2),z.2)
      | some (.inr (v,y)) =>
        (execute k y (m-z.2)).map (fun w =>
          add z.1.2 z.2 ((Scribe.keep v w.1.1,w.1.2),w.2))

theorem execute_law (k : ℕ) (x : S) (m : ℕ) :
    (D.execute t k x m).send Prod.fst = Scribe.execute t k x m := by
  induction k generalizing x m with
  | zero => simp [execute, Scribe.execute, Paid.send, Paid.ret, PMF.pure_map]
  | succ k ih =>
    rw [execute, Scribe.execute, Paid.send, PMF.map_bind]
    rw [← D.watch_law (t x m), Paid.send, PMF.bind_map]
    congr 1
    funext z
    rcases z with ⟨⟨q,c⟩,u⟩
    cases q with
    | none => simp [PMF.pure_map]
    | some q =>
      cases q with
      | inl b => simp [PMF.pure_map]
      | inr p =>
        rcases p with ⟨v,y⟩
        simp only [PMF.map_comp, Function.comp_def, add]
        have hh := ih y (m-u)
        simp only [Paid.send] at hh
        rw [← hh, PMF.map_comp]
        rfl

theorem execute_bound (h : ∀ x m, (t x m).Within m) (k : ℕ) (x : S) (m : ℕ) :
    Covered (D.execute t k x m) m := by
  induction k generalizing x m with
  | zero =>
    intro z hz
    obtain rfl : z = (((some false,[]),0,0),0) := by simpa [execute,Paid.ret] using hz
    exact ⟨le_rfl,Nat.zero_le _⟩
  | succ k ih =>
    intro z hz
    rw [execute] at hz
    obtain ⟨a,ha,hz⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
    obtain ⟨hc,hu⟩ := D.watch_bound (t x m) (h x m) a ha
    rcases a with ⟨⟨q,c⟩,u⟩
    simp only at hc hu
    cases q with
    | none =>
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp hz
      exact ⟨le_trans hc hu, le_rfl⟩
    | some q =>
      cases q with
      | inl b =>
        obtain rfl := (PMF.mem_support_pure_iff _ _).mp hz
        exact ⟨hc,hu⟩
      | inr p =>
        rcases p with ⟨v,y⟩
        let f := fun w : ( (Option Bool × List V) × ℕ × ℕ) × ℕ =>
          ((Scribe.keep v w.1.1,w.1.2),w.2)
        have hf : Covered ((D.execute t k y (m-u)).map f) (m-u) := by
          intro w hw
          obtain ⟨r,hr,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hw
          exact ih y (m-u) r hr
        have hb := add_bound hf hc hu
        apply hb z
        rw [PMF.map_comp]
        exact hz

end PathPrinting.Observer
