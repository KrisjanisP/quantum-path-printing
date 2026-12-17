module

public import PathPrinting.TossTree

@[expose] public section
noncomputable section
namespace PathPrinting.Hidden

/-- Classical adaptive printing. A draw can select an entire random
tape or supply fresh randomness after any reply. A query returns a
finite encoding, which may depend on the classical transcript. -/
inductive Toss (I A V : Type) : ℕ → Type 1 where
  | stop {t} : Toss I A V t
  | write {t} (v : V) (k : Toss I A V t) : Toss I A V t
  | draw {t} {S : Type} (p : PMF S) (k : S → Toss I A V t) : Toss I A V t
  | ask {t} {B : Type} [Fintype B] (i : I) (code : A → B)
      (k : B → Toss I A V t) : Toss I A V (t+1)

namespace Toss
variable {I A V : Type} {T : ℕ}

/-- The accumulated string is never passed to a continuation. -/
def run : {T : ℕ} → Toss I A V T → (I → A) → List V → PMF (List V)
  | _, .stop, _, w => PMF.pure w
  | _, .write v k, o, w => k.run o (w ++ [v])
  | _, .draw p k, o, w => p.bind fun s => (k s).run o w
  | _, @Toss.ask _ _ _ _ _ _ i code k, o, w => (k (code (o i))).run o w

/-- The sampled deterministic tree is independent of the oracle. The
coupling only needs the marginal for the reply that actually occurs. -/
theorem freeze (s : Toss I A V T) (w : List V) :
    ∃ d : PMF (Tree I A (List V) T), ∀ o, d.map (fun t => t.run o) = s.run o w := by
  induction s generalizing w with
  | stop => exact ⟨PMF.pure (.stop w), fun o => by rw [PMF.pure_map]; rfl⟩
  | write v k ih => exact ih (w ++ [v])
  | draw p k ih =>
    choose d hd using fun a => ih a w
    refine ⟨p.bind d,fun o => ?_⟩
    simp only [run,PMF.map_bind,hd]
  | @ask t B _ i code k ih =>
    choose d hd using fun a => ih a w
    have : Nonempty (Tree I A (List V) t) := ⟨.stop []⟩
    obtain ⟨a,ha⟩ := couple_replies d
    refine ⟨a.map (fun f => Tree.ask i (fun x => f (code x))),fun o => ?_⟩
    rw [run,← hd _ o,← ha]
    simp only [PMF.map_comp,Function.comp_def,Tree.run]

def Wins (s : Toss I A V T) (o : I → A) (w : List V) : Prop :=
  (2:ℝ)/3 ≤ ((s.run o []) w).toReal

theorem random_tape (s : Toss I A V T) :
    ∃ d : PMF (Tree I A (List V) T), Hidden.Wins d = s.Wins := by
  obtain ⟨d,hd⟩ := s.freeze []
  exact ⟨d,by funext o w; simp only [Hidden.Wins,Wins,hd]⟩

end Toss
end PathPrinting.Hidden
