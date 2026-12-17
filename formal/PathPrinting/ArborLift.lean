module

public import PathPrinting.ArborUses
public import PathPrinting.ArborValid

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor
variable {V A : Type} [Fintype V] (b : Setup V) (c : V → ℕ) (a : ℕ)

theorem driver_ok (x : StreamState V a) : (driver b c a x).Uses opOK :=
  (program_ok b a x).replace (lower b c) (lower_ok b c)

theorem trim_ok {t : Micro b c a A} (h : t.Uses opOK) (m : ℕ) : (trim t m).Uses opOK := by
  induction t generalizing m with
  | stop => trivial
  | ask i k ih =>
    rw [trim]
    split
    · exact ⟨h.1,fun x => ih x (h.2 x) _⟩
    · exact ⟨trivial,fun _ => trivial⟩

theorem schedule_ok (x : StreamState V a) (m : ℕ) : (schedule b c a x m).Uses opOK :=
  trim_ok b c (a+2) (driver_ok b c a x) m

variable (f : ∀ i : Op b c (a+2), Paid (Output i)) (G : SimpleGraph V)
  (hf : ∀ i, opOK i → f i = pay G i)
include hf

theorem execute_of_ok (k : ℕ) (x : StreamState V a) (m : ℕ) :
    execute b c a f k x m = (run b a G c).limited k x m := by
  induction k generalizing x m with
  | zero => rfl
  | succ k ih =>
    rw [execute,(schedule_ok b c a x m).serve_eq f (pay G) hf,schedule_eq,Scribe.limited]
    congr 1
    funext z
    rcases z with ⟨_ | (_ | ⟨v,y⟩),i⟩
    · rfl
    · rfl
    · exact congrArg (PMF.map _) (ih y (m-i))

theorem start_of_ok (K M : ℕ) : start b c a f K M = law b a G c K M :=
  execute_of_ok _ _ _ _ _ hf _ _ _

end PathPrinting.Forest.Arbor
