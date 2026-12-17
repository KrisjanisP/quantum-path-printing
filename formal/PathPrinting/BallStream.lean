module

public import PathPrinting.BallPrint
public import PathPrinting.ScribeLaw

@[expose] public section
noncomputable section
namespace PathPrinting.Balls.Stream

open Paid

variable {V : Type} [LinearOrder V]

inductive Command (V : Type)
  | write (v : V)
  | call (n : ℕ) (x y : V)

abbrev Stack (V : Type) := List (Command V)

/-- The state contains only pending commands, never the output already written. -/
def step (ask : Node V) (m : ℕ) : Scribe V (Stack V)
  | [] => ret (.inl true)
  | .write v :: rest => ret (.inr (some v, rest))
  | .call 0 _ _ :: rest => ret (.inr (none, rest))
  | .call (n+1) x y :: rest =>
      (build ask m {x} {y}).send fun g =>
        .inr (none, match (getCell g x y).2 with
          | .inl r => r.map Command.write ++ rest
          | .inr z => .call n x z :: .call n z y :: rest)

/-- A public bound is needed only for leaves that occur with nonzero
probability, including the table's charge in the support test. -/
def LeafBound (ask : Node V) (m R : ℕ) : Prop :=
  ∀ x y g c, (g,c) ∈ (build ask m {x} {y}).support →
    ∀ r, (getCell g x y).2 = .inl r → r.length ≤ R

def ticks (R : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => 1 + (2 * ticks R n + R)

theorem run_nil (ask : Node V) (m k : ℕ) :
    (step ask m).run (k+1) [] = ret (true,[]) := by
  rw [Scribe.run_succ, step, ret_seq]
  rfl

theorem run_write (ask : Node V) (m k : ℕ) (v : V) (rest : Stack V) :
    (step ask m).run (k+1) (.write v :: rest) =
      ((step ask m).run k rest).send (fun b => (b.1,v::b.2)) := by
  rw [Scribe.run_succ, step, ret_seq]
  rfl

theorem run_call_zero (ask : Node V) (m k : ℕ) (x y : V) (rest : Stack V) :
    (step ask m).run (k+1) (.call 0 x y :: rest) = (step ask m).run k rest := by
  rw [Scribe.run_succ, step, ret_seq, Scribe.respond_none]

def prepend (l : List V) (b : Bool × List V) := (b.1,l ++ b.2)

def before (p : Paid (List V)) (q : Paid (Bool × List V)) :=
  p.seq fun r => q.send (prepend r)

omit [LinearOrder V] in
theorem before_pair (l r : Paid (List V)) (q : Paid (Bool × List V)) :
    before (l.seq fun a => r.send fun b => a ++ b) q = before l (before r q) := by
  simp only [before,seq_assoc,seq_send,send_seq,send_send]
  apply seq_congr
  intro a _ _
  apply seq_congr
  intro b _ _
  congr 1
  funext t
  simp [prepend,List.append_assoc]

/-- In the continuation invariant the suffix law is fixed *before*
running the prefix. That law already includes all suffix charges. -/
def Stable (ask : Node V) (m : ℕ) (rest : Stack V) (j : ℕ) (q : Paid (Bool × List V)) :=
  ∀ k ≥ j, (step ask m).run k rest = q

variable {ask : Node V} {m R j : ℕ} {rest : Stack V} {q : Paid (Bool × List V)}

theorem Stable.writes (hs : Stable ask m rest j q) (l : List V) :
    Stable ask m (l.map Command.write ++ rest) (l.length+j) (q.send (prepend l)) := by
  induction l with
  | nil =>
    intro k hk
    exact (hs k (by simpa using hk)).trans (Paid.send_id q).symm
  | cons v l ih =>
    intro k hk
    rw [List.length_cons] at hk
    cases k with
    | zero => omega
    | succ k =>
      rw [List.map_cons,List.cons_append,run_write,ih k (by omega),send_send]
      rfl

theorem Stable.call (hb : LeafBound ask m R) (n : ℕ) (x y : V)
    (hs : Stable ask m rest j q) :
    Stable ask m (.call n x y :: rest) (ticks R n + j) (before (emit ask m n x y) q) := by
  induction n generalizing x y rest j q with
  | zero =>
    intro k hk
    rw [ticks] at hk
    cases k with
    | zero => omega
    | succ k =>
      rw [run_call_zero,hs k (by omega),emit,before,ret_seq]
      exact (Paid.send_id q).symm
  | succ n ih =>
    intro k hk
    rw [ticks] at hk
    cases k with
    | zero => omega
    | succ k =>
      rw [Scribe.run_succ,step,seq_send,emit,before,seq_assoc]
      apply seq_congr
      intro g c hg
      rw [Scribe.respond_none]
      cases he : (getCell g x y).2 with
      | inl l =>
        have hl := hb x y g c hg l he
        rw [ret_seq]
        exact hs.writes l k (by omega)
      | inr z =>
        have hr := ih z y hs
        have hl := ih x z hr
        exact (hl k (by omega)).trans (before_pair _ _ _).symm

theorem stream_eq (hb : LeafBound ask m R) (s t : V) {k : ℕ} (hk : ticks R m + 2 ≤ k) :
    (step ask m).run k [.write s,.call m s t] =
      (printPath ask m s t).send (fun r => (true,r)) := by
  have hs : Stable ask m [] 1 (ret (true,[])) := by
    intro n hn
    cases n with
    | zero => omega
    | succ n => exact run_nil _ _ _
  cases k with
  | zero => omega
  | succ k =>
    rw [run_write,(hs.call hb m s t) k (by omega),before,printPath,send_send]
    have he : ∀ l : List V, ((ret (true,[])).send (prepend l)) = ret (true,l) := by
      intro l
      rw [send_ret]
      simp [prepend]
    simp only [he,send_seq,send_ret]
    rw [← seq_send _ (fun r => (true,s::r)) Paid.ret,seq_ret]

end PathPrinting.Balls.Stream
