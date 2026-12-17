module

public import PathPrinting.OuterProgram

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Outer.Engine
open Paid Portal Scribe
variable {V E : Type} [DecidableEq V] {M : E → Type} {c : Engine V E M}
    {T m : ℕ} {stack : List (Frame V E)} {p : Film V}

theorem stable_middle (ht : ∀ e, c.limit e ≤ T)
    (h : Stable c.step (.loop stack) m p) (e : E) (x y a b : V) :
    Stable c.step (.loop (.submit e x y a b :: stack)) (T+2+m)
      (follow (c.middle e x y a b) p) := by
  intro i hi
  obtain _|i := i
  · omega
  rw [run_succ,step,ret_seq,respond_none]
  exact h.join (c.ink e x y a b) (Work.run stack e x y a b)
    (fun _ => rfl) (fun _ _ => rfl) (c.limit e) (c.beginAt e) i (by have := ht e; omega)

/-- Every pending stack is a possible continuation. In particular,
failure of the left child suppresses both remaining calls. -/
theorem stable_call (ht : ∀ e, c.limit e ≤ T) (k : ℕ) (x y : V)
    (h : Stable c.step (.loop stack) m p) :
    Stable c.step (.loop (.call k x y :: stack)) (duration T k+m) (follow (c.film k x y) p) := by
  induction k generalizing m stack p x y with
  | zero =>
    intro i hi
    rw [duration] at hi
    obtain _|i := i
    · omega
    rw [run_succ,step,film,follow,ret_seq]
    by_cases he : x = y
    · rw [ite_eq_left he,ret_seq,respond_none,h i (by omega)]
      simp [Scribe.chain,he,send_id]
    · simp [he,ret_seq,respond,Scribe.chain]
  | succ k ih =>
    intro i hi
    rw [duration] at hi
    obtain _|i := i
    · omega
    rw [run_succ,step]
    by_cases he : x = y
    · subst y
      rw [ite_eq_left rfl,ret_seq,respond_none,h i (by omega),film_self,follow,ret_seq]
      simp [Scribe.chain,send_id]
    rw [ite_eq_right he,film,ite_eq_right he,seq_send,follow,seq_assoc]
    congr 1
    funext z
    rcases z with _ | ⟨e,a,b⟩
    · simp [dispatch,respond,ret_seq,Scribe.chain]
    rw [dispatch,respond_none]
    have hr := ih b y h
    have hm := stable_middle ht hr e x y a b
    have hl := ih x a hm
    rw [hl i (by omega)]
    change _ = follow (follow _ (follow _ _)) _
    rw [follow_assoc,follow_assoc]

def prepend (x : V) (z : Bool × List V) := (z.1,x::z.2)

theorem execute_eq (ht : ∀ e, c.limit e ≤ T) (k : ℕ) (x y : V) :
    c.execute T k x y = (c.film k x y).send (prepend x) := by
  have he : Stable c.step (.loop []) 1 (ret (true,[])) := by
    intro i hi
    obtain _|i := i
    · omega
    rw [run_succ,step,ret_seq,respond]
  rw [execute,run_succ,step,ret_seq,respond,stable_call ht k x y he _ le_rfl,follow_done]
  rfl

end PathPrinting.Blocks.Outer.Engine
