module

public import PathPrinting.InspectPublic

@[expose] public section
noncomputable section
namespace PathPrinting.Scribe
open Paid
variable {V S T : Type}

def chain (q : Paid (Bool × List V)) (z : Bool × List V) : Paid (Bool × List V) :=
  if z.1 then q.send (fun r => (r.1,z.2 ++ r.2)) else ret z

def enter (f : S → T) (s : T) : Tick V S → Tick V T
  | .inl true => .inr (none,s)
  | .inl false => .inl false
  | .inr (v,x) => .inr (v,f x)

def Stable (step : Scribe V T) (s : T) (k : ℕ) (p : Paid (Bool × List V)) :=
  ∀ i ≥ k, step.run i s = p

theorem Stable.join {step : Scribe V T} {s : T} {k : ℕ} {p : Paid (Bool × List V)}
    (h : Stable step s k p) (sub : Scribe V S) (f : ℕ → S → T)
    (h0 : ∀ x, step (f 0 x) = ret (.inl false))
    (hs : ∀ j x, step (f (j+1) x) = (sub x).send (enter (f j) s))
    (m : ℕ) (x : S) : Stable step (f m x) (m+1+k) ((sub.run m x).seq (chain p)) := by
  induction m generalizing x with
  | zero =>
    intro i hi
    cases i with
    | zero => omega
    | succ i =>
      rw [run_succ,h0,ret_seq]
      simp [respond,run,ret_seq,chain]
  | succ m ih =>
    intro i hi
    cases i with
    | zero => omega
    | succ i =>
      rw [run_succ step i,hs,seq_send,run_succ sub m,seq_assoc]
      congr 1
      funext t
      rcases t with b | ⟨v,y⟩
      · cases b with
        | false => simp [enter,respond,ret_seq,chain]
        | true =>
          rw [enter,respond_none,respond,ret_seq]
          simp only [chain,ite_true,List.nil_append]
          change step.run i s = p.send (fun r => r)
          rw [send_id]
          exact h i (by omega)
      · simp only [enter,respond]
        rw [ih y i (by omega),send_seq,seq_send]
        congr 1
        funext z
        rcases z with ⟨b,l⟩
        cases b <;> simp [chain,append,send_send,send_ret,List.append_assoc]

end PathPrinting.Scribe
