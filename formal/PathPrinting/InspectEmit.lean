module

public import PathPrinting.InspectStack

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Inspection
open Paid

variable {V S : Type}

def after (R : Bool × List V → Prop) (xs : List V) (z : Bool × List V) :=
  R (z.1,xs ++ z.2)

/-- Every successful continuation after these commands sees the
specified prefix on the output tape. The predicates are observations,
never arguments to the machine. -/
def Plays (step : Scribe V (List S)) (jobs : List S) (xs : List V) (k : ℕ) (A δ : ℝ) :=
  ∀ (s : List S) (R : Bool × List V → Prop) (m : ℕ) (B ε : ℝ), 0 ≤ ε →
    (∀ i ≥ m, Meets (step.run i s) (after R xs) B ε) →
    ∀ i ≥ k+m, Meets (step.run i (jobs ++ s)) R (A+B) (δ+ε)

namespace Plays
variable {step : Scribe V (List S)} {jobs more : List S} {xs ys : List V}
    {k l : ℕ} {A B δ ε : ℝ}

theorem weaken (h : Plays step jobs xs k A δ) (hk : k ≤ l) (ha : A ≤ B) (hd : δ ≤ ε) :
    Plays step jobs xs l B ε := by
  intro s R m C η hη ht i hi
  exact (h s R m C η hη ht i (by omega)).weaken (fun _ z => z)
    (add_le_add_left ha _) (add_le_add_left hd _)

theorem append (h : Plays step jobs xs k A δ) (h' : Plays step more ys l B ε)
    (he : 0 ≤ ε) : Plays step (jobs ++ more) (xs ++ ys) (k+l) (A+B) (δ+ε) := by
  intro s R m C η hη ht i hi
  rw [List.append_assoc,add_assoc A,add_assoc δ]
  refine h (more ++ s) R (l+m) (B+C) (ε+η) (add_nonneg he hη) ?_ i (by omega)
  apply h' s (after R xs) m C η hη
  have heq : after (after R xs) ys = after R (xs ++ ys) := by
    funext z
    simp only [after,List.append_assoc]
  rw [heq]
  exact ht

theorem silent {t : S} (h : Plays step jobs xs k A δ)
    (hs : ∀ s, step (t :: s) = ret (.inr (none,jobs ++ s))) :
    Plays step [t] xs (k+1) A δ := by
  intro s R m C η hη ht i hi
  obtain _|i := i
  · omega
  rw [List.singleton_append,Scribe.run_succ,hs,ret_seq,Scribe.respond_none]
  exact h s R m C η hη ht i (by omega)

theorem empty : Plays step [] [] 0 0 0 := by
  intro s R m C η _ ht i hi
  rw [List.nil_append,zero_add,zero_add]
  exact ht i (by omega)

theorem write {t : S} {v : V} (hs : ∀ s, step (t :: s) = ret (.inr (some v,s))) :
    Plays step [t] [v] 1 0 0 := by
  intro s R m C η _ ht i hi
  obtain _|i := i
  · omega
  rw [List.singleton_append,Scribe.run_succ,hs,ret_seq,Scribe.respond,zero_add,zero_add]
  exact (ht i (by omega)).send (fun _ hz => hz)

theorem ask {I : Type} {t : S} {p : Paid I} {P : I → Prop} (next : I → List S)
    (hs : ∀ s, step (t :: s) = p.send (fun z => .inr (none,next z ++ s)))
    (hp : Meets p P A δ) (he : 0 ≤ ε) (hn : ∀ z, P z → Plays step (next z) xs k B ε) :
    Plays step [t] xs (k+1) (A+B) (δ+ε) := by
  intro s R m C η hη ht i hi
  obtain _|i := i
  · omega
  rw [List.singleton_append,Scribe.run_succ,hs,seq_send,add_assoc A,add_assoc δ]
  refine hp.seq (add_nonneg he hη) ?_
  intro z hz
  rw [Scribe.respond_none]
  exact hn z hz s R m C η hη ht i (by omega)

theorem run (h : Plays step jobs xs k A δ) (hs : step [] = ret (.inl true))
    (i : ℕ) (hi : k+1 ≤ i) :
    Meets (step.run i jobs) (· = (true,xs)) A δ := by
  have hend (j : ℕ) (hj : 1 ≤ j) :
      Meets (step.run j []) (after (· = (true,xs)) xs) 0 0 := by
    obtain _|j := j
    · omega
    rw [Scribe.run_succ,hs,ret_seq,Scribe.respond]
    exact ret_meets (by simp [after]) le_rfl le_rfl
  simpa only [List.append_nil,add_zero] using h [] _ 1 0 0 le_rfl hend i hi

end Plays
end PathPrinting.Blocks.Inspection
