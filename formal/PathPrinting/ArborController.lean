module

public import PathPrinting.ArborBridge
public import PathPrinting.ArborCell

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor
open SimpleGraph CutPlan

variable {V : Type} [Fintype V] (b : Setup V) {a : ℕ} (T : ℕ) (z : Symbol V a)

abbrev Move (s : V) (T a : ℕ) := Option (Raw s T a × List V)

def down (s : Frames V a) (A : Dates V a) (x : V) : Script V a (Move b.s T a) :=
  let Q := shape b.s T a
  (exit b T z s A x).bind fun e =>
    (tally b T z s A x (lastOf b.t e)).bind fun d =>
      (save b T z s A x e).post fun k =>
        if 0 < d.2 ∧ d.2 ≤ 1 + Q.L*Q.N^16 then
          some (⟨.enter,⟨d.2,k⟩ :: s,d.1,x⟩,[])
        else none

def across (n : ℕ) (k : Option (Label V a)) (s : Frames V a) (A : Dates V a) (x : V) :
    Script V a (Move b.s T a) :=
  (exit b T z s A x).bind fun e =>
    (cross b T z s A x (lastOf b.t e)).post fun o =>
      o.map fun v => (⟨.enter,⟨n+1,k⟩ :: s,A,v.2⟩,[v.2])

def move : Raw b.s T a → Script V a (Move b.s T a)
  | ⟨.enter,s,A,x⟩ =>
    if s.length = (shape b.s T a).m then .stop (some (⟨.back,s,A,x⟩,[]))
    else if s.length < (shape b.s T a).m then down b T z s A x
    else .stop none
  | ⟨.back,[],_,_⟩ | ⟨.back,⟨0,_⟩ :: _,_,_⟩ => .stop none
  | ⟨.back,⟨1,_⟩ :: s,A,x⟩ =>
    .stop (some (⟨.back,s,(shape b.s T a).rewind A s.length,x⟩,[]))
  | ⟨.back,⟨n+2,k⟩ :: s,A,x⟩ => across b T z n k s A x

variable {G : SimpleGraph V} (c : V → ℕ) (p : G.Walk b.s b.t)

def sendMove {T a : ℕ} (o : Move b.s T a) :=
  o.map fun r => (lift p r.1,r.2)

theorem down_eq (s : Frames V a) (A : Dates V a) (x : V) :
    ((down b T z s A x).serve (respond b G c)).send (sendMove b p) =
      (loaded b p c T z).descend s A x := by
  simp only [down,Dialogue.serve_bind,Dialogue.serve_post,exit_eq b _ _ _ _ _ c p,
    tally_eq b _ _ _ _ _ _ c p,Paid.send_seq,Meter.descend]
  refine Paid.seq_congr _ fun e w he => ?_
  rw [save_eq b T z s A x c p he]
  erw [Paid.send_seq]
  refine Paid.seq_congr _ fun d _ _ => ?_
  rw [Paid.send_send]
  congr 1
  funext k
  rw [show (scheme p T (a+3)).L = (shape b.s T a).L from rfl,
      show (scheme p T (a+3)).N = (shape b.s T a).N from rfl]
  split <;> rfl

theorem across_eq (n : ℕ) (k : Option (Label V a)) (s : Frames V a) (A : Dates V a) (x : V) :
    ((across b T z n k s A x).serve (respond b G c)).send (sendMove b p) =
      (loaded b p c T z).sibling n k s A x := by
  simp only [across,Dialogue.serve_bind,Dialogue.serve_post,exit_eq b _ _ _ _ _ c p,
    cross_eq b _ _ _ _ _ _ c p,Paid.send_seq,Paid.send_send,Meter.sibling]
  refine Paid.seq_congr _ fun e _ _ => ?_
  congr 1
  funext o
  cases o <;> rfl

theorem move_eq (u : Raw b.s T a) :
    ((move b T z u).serve (respond b G c)).send (sendMove b p) =
      (loaded b p c T z).step (lift p u) := by
  rcases u with ⟨phase,s,A,x⟩
  cases phase with
  | enter =>
    have hm : (scheme p T (a+3)).m = (shape b.s T a).m := rfl
    simp only [move,lift,Meter.step,hm]
    split
    · rw [Dialogue.serve,Paid.send_ret]; rfl
    split
    · exact down_eq b T z c p s A x
    · rw [Dialogue.serve,Paid.send_ret]; rfl
  | back =>
    rcases s with _ | ⟨⟨_ | _ | n,k⟩,s⟩
    · rw [move,Dialogue.serve,Paid.send_ret]; rfl
    · rw [move,Dialogue.serve,Paid.send_ret]; rfl
    · rw [move,Dialogue.serve,Paid.send_ret]; rfl
    · exact across_eq b T z c p n k s A x

end PathPrinting.Forest.Arbor
