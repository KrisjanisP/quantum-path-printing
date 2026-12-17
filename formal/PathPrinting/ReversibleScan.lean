module

public import Mathlib.Data.Fintype.Card

@[expose] public section

namespace PathPrinting.Ripple

abbrev Label (b : ℕ) := Fin (2^b) × (Fin (b+1) → Bool) × Bool

def blank {b : ℕ} (j : Fin (2^b)) (t : Bool) : Label b :=
  (j, fun _ => false, t)

inductive Gate (b : ℕ)
  | step (i : Fin b) (f : Bool → Bool → Bool)
  | copy

def Gate.act {b : ℕ} : Gate b → Label b → Label b
  | .step i f, (j, s, t) =>
    (j, Function.update s i.succ
      (s i.succ ^^ f ((BitVec.ofFin j).getLsbD i.val) (s i.castSucc)), t)
  | .copy, (j, s, t) => (j, s, t ^^ s (Fin.last b))

theorem Gate.act_involutive {b : ℕ} (g : Gate b) (x : Label b) :
    g.act (g.act x) = x := by
  rcases x with ⟨j, s, t⟩
  cases g with
  | copy =>
    simp [Gate.act]
  | step i f =>
    have h : i.castSucc ≠ i.succ := by
      intro e
      have := congrArg Fin.val e
      simp at this
    simp only [Gate.act, Function.update_self, Function.update_of_ne h]
    congr 2
    funext a
    by_cases ha : a = i.succ
    · subst a
      simp
    · simp [Function.update_of_ne ha]

abbrev Code (b : ℕ) := List (Gate b)

def Code.run {b : ℕ} (p : Code b) (x : Label b) : Label b :=
  p.foldl (fun x g => g.act x) x

theorem Code.run_append {b : ℕ} (p q : Code b) (x : Label b) :
    (p ++ q).run x = q.run (p.run x) := by
  simp [Code.run, List.foldl_append]

theorem Code.reverse_run {b : ℕ} (p : Code b) (x : Label b) :
    Code.run p.reverse (p.run x) = x := by
  induction p generalizing x with
  | nil => rfl
  | cons g p ih =>
    rw [List.reverse_cons]
    change Code.run (p.reverse ++ [g]) (Code.run p (g.act x)) = x
    rw [Code.run_append, ih]
    exact g.act_involutive x

def value {b : ℕ} (f : ℕ → Bool → Bool → Bool) (j : Fin (2^b)) : ℕ → Bool
  | 0 => false
  | i+1 => f i ((BitVec.ofFin j).getLsbD i) (value f j i)

def prefixSteps (b : ℕ) (f : ℕ → Bool → Bool → Bool) : (k : ℕ) → k ≤ b → Code b
  | 0, _ => []
  | k+1, h => prefixSteps b f k (by omega) ++ [.step ⟨k,h⟩ (f k)]

def steps (b : ℕ) (f : ℕ → Bool → Bool → Bool) : Code b :=
  prefixSteps b f b le_rfl

theorem prefixSteps_length {b : ℕ} (f : ℕ → Bool → Bool → Bool) (k : ℕ) (h : k ≤ b) :
    (prefixSteps b f k h).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [prefixSteps,List.length_append,ih]; rfl

theorem prefixSteps_run {b : ℕ} (f : ℕ → Bool → Bool → Bool) (j : Fin (2^b))
    (t : Bool) (k : ℕ) (h : k ≤ b) :
    (prefixSteps b f k h).run (blank j t) =
      (j,fun r => if r.val ≤ k then value f j r.val else false,t) := by
  induction k with
  | zero =>
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    funext r
    change false = if r.val ≤ 0 then value f j r.val else false
    split
    · rw [show r.val = 0 by omega]; rfl
    · rfl
  | succ k ih =>
    rw [prefixSteps,Code.run_append,ih]
    let i : Fin b := ⟨k,h⟩
    simp only [Code.run,List.foldl_cons,List.foldl_nil,Gate.act]
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    funext r
    by_cases hr : r = i.succ
    · subst r
      simp [i,value,show ¬ k+1 ≤ k by omega]
    · have hne : r.val ≠ k+1 := fun e => hr (Fin.ext e)
      dsimp only
      rw [Function.update_of_ne hr]
      split_ifs <;> first | rfl | omega

theorem steps_run {b : ℕ} (f : ℕ → Bool → Bool → Bool) (j : Fin (2^b)) (t : Bool) :
    (steps b f).run (blank j t) = (j,fun r => value f j r.val,t) := by
  rw [steps,prefixSteps_run]
  simp [show ∀ r : Fin (b+1), r.val ≤ b from fun r => Nat.le_of_lt_succ r.isLt]

def program (b : ℕ) (f : ℕ → Bool → Bool → Bool) : Code b :=
  steps b f ++ [Gate.copy] ++ (steps b f).reverse

theorem program_length (b : ℕ) (f : ℕ → Bool → Bool → Bool) :
    (program b f).length = 2*b+1 := by
  simp [program, steps, prefixSteps_length, Nat.two_mul, Nat.add_assoc]

theorem program_run {b : ℕ} (f : ℕ → Bool → Bool → Bool) (j : Fin (2^b)) (t : Bool) :
    (program b f).run (blank j t) = blank j (t ^^ value f j b) := by
  rw [program,Code.run_append,Code.run_append,steps_run]
  have he := (steps b f).reverse_run (blank j (t ^^ value f j b))
  rw [steps_run] at he
  exact he

end PathPrinting.Ripple
