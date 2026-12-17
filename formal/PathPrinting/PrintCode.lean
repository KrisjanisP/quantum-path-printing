module

public import PathPrinting.PrintArrows

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open Paid SimpleGraph

/-- A finite continuation program. A decision sees one reply, never
the list of writes. A failed subprogram skips its continuation. -/
inductive Script (V I : Type)
  | halt (ok : Bool)
  | put (a : Arrow V I) (rest : Script V I)
  | ask (law : Paid (Option (Arrow V I))) (next : Option (Arrow V I) → Script V I)

namespace Script
variable {V I : Type}

def pipe : Script V I → Script V I → Script V I
  | .halt b, q => if b then q else .halt false
  | .put a p, q => .put a (p.pipe q)
  | .ask law f, q => .ask law (fun a => (f a).pipe q)

abbrev Result (V I : Type) := Bool × List (Arrow V I)

def eval : Script V I → Paid (Result V I)
  | .halt b => ret (b,[])
  | .put a p => p.eval.send (Scribe.append (some a))
  | .ask law f => law.seq fun z => (f z).eval

def thenRun (q : Paid (Result V I)) (z : Result V I) : Paid (Result V I) :=
  if z.1 then q.send (fun r => (r.1,z.2 ++ r.2)) else ret z

theorem eval_pipe (p q : Script V I) : (p.pipe q).eval = p.eval.seq (thenRun q.eval) := by
  induction p with
  | halt b =>
    cases b
    · simp [pipe,eval,ret_seq,thenRun]
    · simp [pipe,eval,ret_seq,thenRun,send]
      exact (PMF.map_id _).symm
  | put a p ih =>
    simp only [pipe,eval,ih,seq_send,send_seq]
    congr 1
    funext z
    cases z with
    | mk b l =>
      cases b <;> simp [thenRun,send_send,send_ret,Scribe.append]
  | ask law f ih => simp only [pipe,eval,ih,Paid.seq_assoc]

/-- One inspected selection per request tick. Output and terminal
ticks are separate. `eval` is a projection for reasoning only. -/
def step : Scribe (Arrow V I) (Script V I)
  | .halt b => ret (.inl b)
  | .put a p => ret (.inr (some a,p))
  | .ask law f => law.send fun z => .inr (none,f z)

def Fits : Script V I → ℕ → Prop
  | .halt _, k => 1 ≤ k
  | .put _ p, k => 1 ≤ k ∧ p.Fits (k-1)
  | .ask _ f, k => 1 ≤ k ∧ ∀ z, (f z).Fits (k-1)

theorem Fits.run {p : Script V I} {k : ℕ} (h : p.Fits k) :
    Scribe.run step k p = p.eval := by
  induction p generalizing k with
  | halt b =>
    cases k with
    | zero => simp [Fits] at h
    | succ k => simp [Scribe.run,step,ret_seq,eval]
  | put a p ih =>
    cases k with
    | zero => simp [Fits] at h
    | succ k => simp [Scribe.run,step,ret_seq,eval,ih (k := k) h.2]
  | ask law f ih =>
    cases k with
    | zero => simp [Fits] at h
    | succ k =>
      simp only [Scribe.run,step,seq_send,eval]
      congr 1
      funext z
      rw [ih z (k := k) (h.2 z)]
      simp [Scribe.append,send]
      exact PMF.map_id _

end Script
end PathPrinting.Electrical
