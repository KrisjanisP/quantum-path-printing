module

public import PathPrinting.ScribeLaw
public import PathPrinting.DelayedDraw

@[expose] public section
noncomputable section
namespace PathPrinting.Scribe

/-- Instructions for trying one symbol at a time. `pass` is used first
in silent mode and then, on acceptance, with the same symbol in print mode. -/
structure Retry (V A S : Type) where
  root : A → Paid Bool
  pass : A → Bool → Scribe V S
  start : S
  source : V
  fuel : ℕ
  count : ℕ

abbrev Office (A S : Type) (k f : ℕ) :=
  Fin (k+1) × Option (A × Bool × Fin (f+1) × S)

def counter (k i : ℕ) : Fin (k+1) := ⟨min i k,Nat.lt_succ_of_le (min_le_right _ _)⟩

theorem counter_val {k i : ℕ} (h : i ≤ k) : (counter k i).val = i := min_eq_left h

namespace Retry

open SeedWalk
variable {V A S : Type} (P : Retry V A S)

abbrev State := Office A S P.count P.fuel

def draw (i : ℕ) : P.State := (counter P.count i,none)
def busy (i : ℕ) (a : A) (write : Bool) (j : ℕ) (s : S) : P.State :=
  (counter P.count i,some (a,write,counter P.fuel j,s))

/-- At the end of printing the observable result is the stream, even
if this pass returned false. Failed rehearsals release their symbol. -/
def finish (i : ℕ) (a : A) (write ok : Bool) : Tick V P.State :=
  if write then .inl true
  else if ok then .inr (some P.source,P.busy i a true P.fuel P.start)
  else .inr (none,P.draw i)

def advance (i : ℕ) (a : A) (write : Bool) (j : ℕ) : Tick V S → Tick V P.State
  | .inl b => P.finish i a write b
  | .inr (v,s) => .inr (if write then v else none,P.busy i a write j s)

def beginPass (i : ℕ) (a : A) (live : Bool) : Tick V P.State :=
  .inr (none,if live then P.busy i a false P.fuel P.start else P.draw i)

variable [Fintype A] [Nonempty A]

def step : Scribe V P.State
  | (i,none) => match i.val with
    | 0 => Paid.ret (.inl true)
    | j+1 => (uniformCall A).seq fun a => (P.root a).send (P.beginPass j a)
  | (i,some (a,w,j,s)) => match j.val with
    | 0 => Paid.ret (P.finish i.val a w false)
    | t+1 => (P.pass a w s).send (P.advance i.val a w t)

theorem step_draw {i : ℕ} (hi : i+1 ≤ P.count) :
    P.step (P.draw (i+1)) =
      (uniformCall A).seq (fun a => (P.root a).send (P.beginPass i a)) := by
  simp only [draw,step,counter_val hi]

theorem step_zero {i : ℕ} (hi : i ≤ P.count) (a : A) (w : Bool) (s : S) :
    P.step (P.busy i a w 0 s) = Paid.ret (P.finish i a w false) := by
  simp only [busy,step,counter_val hi,counter_val (Nat.zero_le _)]

theorem step_next {i j : ℕ} (hi : i ≤ P.count) (hj : j+1 ≤ P.fuel)
    (a : A) (w : Bool) (s : S) :
    P.step (P.busy i a w (j+1) s) =
      (P.pass a w s).send (P.advance i a w j) := by
  simp only [busy,step,counter_val hi,counter_val hj]

def test (a : A) : Paid Bool := (P.root a).seq fun b =>
  if b then ((P.pass a false).run P.fuel P.start).send Prod.fst else Paid.ret false

def emit (a : A) : Paid (List V) :=
  ((P.pass a true).run P.fuel P.start).send (fun z => P.source :: z.2)

def law (i : ℕ) := freshTrials P.test P.emit [] i

def done (l : List V) : Bool × List V := (true,l)

def budget (i : ℕ) := (P.fuel+2)*i+(P.fuel+1)

end Retry
end PathPrinting.Scribe
