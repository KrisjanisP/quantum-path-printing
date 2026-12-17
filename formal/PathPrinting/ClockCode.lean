module

public import PathPrinting.ClockDispatch
public import PathPrinting.StopMachine

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

open SimpleGraph
variable {V S R : Type} [Fintype V] {G : SimpleGraph V} {s t : V} {a M : ℕ}
  {p : G.Walk s t} {c : V → ℕ} {T : Option ℕ}

/-- In contrast to a proof of admissibility, this instruction stores
the chosen measurement address. Erasing it retains the exact answer
type, PMF, debit and continuation at every possible reply. -/
inductive ClockCommand (p : G.Walk s t) (a : ℕ) (c : V → ℕ) (T : Option ℕ) (S : Type) :
    Type 1 where
  | halt (status : Option Bool) (w : ℕ)
  | go (v : Option V) (w : ℕ) (y : S)
  | seed (next : PairSlot V a → S)
  | read {X : Type} {μ : PMF X} {w : ℕ} (z : ClockReading p (a+5) c T X μ w) (next : X → S)

namespace ClockCommand

def erase : ClockCommand p a c T S → FlatOp (Instruction V (PairSlot V a)) V S
  | .halt b w => .halt b w
  | .go v w y => .go v w y
  | .seed f => .ask _ _ .seed f
  | .read z f => .ask _ _ (.read z.pulse) f

def Limited (M : ℕ) : ClockCommand p a c T S → Prop
  | .read z _ => (z.clock : ℝ) ≤ z.ceiling M
  | _ => True

theorem limited (q : ClockCommand p a c T S) (hu : 0 < ∑ v, c v) (hm : ∑ v, c v ≤ M) :
    q.Limited M := by
  cases q with
  | read z => exact z.bound hu hm
  | _ => trivial

def HasCode (p : G.Walk s t) (a : ℕ) (c : V → ℕ) (T : Option ℕ)
    (op : FlatOp (Instruction V (PairSlot V a)) V S) :=
  ∃ q : ClockCommand p a c T S, q.erase = op

theorem HasCode.relocate {op : FlatOp (Instruction V (PairSlot V a)) V S}
    (h : HasCode p a c T op) (e : S ↪ R) : HasCode p a c T (Flat.relocate e op) := by
  obtain ⟨q,rfl⟩ := h
  cases q with
  | halt b w => exact ⟨.halt b w,rfl⟩
  | go v w y => exact ⟨.go v w (e y),rfl⟩
  | seed f => exact ⟨.seed (fun i => e (f i)),rfl⟩
  | read z f => exact ⟨.read z (fun i => e (f i)),rfl⟩

end ClockCommand

namespace Dispatch
open ClockCommand
variable {r : Dispatch V a} {F B : ℕ}

private theorem start_code (b : Bool) (f : Token (PairSlot V a) b → S) :
    HasCode p a c T (startOp b f) := by
  cases b
  · exact ⟨.go none 0 (f ()),rfl⟩
  · exact ⟨.seed f,rfl⟩

private theorem local_code (x : StreamState V a) (k : Fin (F+1)) (b : Fin (B+1))
    (z : ChoiceAt x) (m : Fin (B+1))
    (op : Operation (Pulse V) (Option (Tick V (StreamState V a))) (dispatchBits (Fintype.card V) a))
    (h : op.Allowed (clockPrice p (a+5) c (savedScale x))) :
    HasCode p a c (savedScale x) (localOp x k b z m op) := by
  rcases op with (_ | (b' | ⟨v,y⟩)) | ⟨w,j⟩ | ⟨μ,w,ok,f⟩
  · exact ⟨.halt none m.val,rfl⟩
  · exact ⟨.halt (some b') 0,rfl⟩
  · exact ⟨.go v 0 ⟨y,k,m,none⟩,rfl⟩
  · rw [localOp]
    split
    · exact ⟨.go none w ⟨x,k,b,some (z,j,debit m w)⟩,rfl⟩
    · exact ⟨.halt none m.val,rfl⟩
  · rw [localOp]
    split
    · obtain ⟨q⟩ := h
      exact ⟨.read q (fun i => ⟨x,k,b,some (z,f i,debit m w)⟩),rfl⟩
    · exact ⟨.halt none m.val,rfl⟩

theorem Addressed.stop (h : r.Addressed p c) (bad : StreamState V a → Bool)
    (y : Frame V a F B) : HasCode p a c (savedScale y.1) (r.stopAt bad F B y) := by
  rcases y with ⟨x,k,b,_ | ⟨z,j,m⟩⟩
  · rw [stopAt]
    split
    · exact ⟨.halt (some false) 0,rfl⟩
    rw [code]
    split
    · exact ⟨.halt (some false) 0,rfl⟩
    · exact start_code _ _
  · exact local_code x k b z m _ (h x _ z j)

end Dispatch
end PathPrinting.Forest
