module

public import PathPrinting.DispatchPower
public import PathPrinting.FlatTick

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Dispatch

variable {V A S : Type} [Fintype V] [Fintype A] [Nonempty A] {a F B : ℕ}

def debit {b : ℕ} (m : Fin (b+1)) (w : ℕ) : Fin (b+1) :=
  ⟨m.val-w,(Nat.sub_le _ _).trans_lt m.isLt⟩

def startOp : (b : Bool) → (Token A b → S) → FlatOp (Instruction V A) V S
  | false, f => .go none 0 (f ())
  | true, f => .ask (uniformSymbol A) 0 .seed f

abbrev Ops (V : Type) [Fintype V] (a F B : ℕ) :=
  FlatOp (Instruction V (PairSlot V a)) V (Frame V a F B)

variable (r : Dispatch V a)

def enter (x : StreamState V a) (k : Fin (F+1)) (b : Fin (B+1)) (z : ChoiceAt x) :
    Frame V a F B :=
  ⟨x,k,b,some (z,(r.table x (balance V b.val) z).init,b)⟩

/-- At an abort settle the balance without a write. At a continuing
halt, commit the optional vertex and discard the whole local state. -/
def commit (k : Fin (F+1)) (m : Fin (B+1)) :
    Option (Tick V (StreamState V a)) → Ops V a F B
  | none => .halt none m.val
  | some (.inl b) => .halt (some b) 0
  | some (.inr (v,y)) => .go v 0 ⟨y,k,m,none⟩

def localOp (x : StreamState V a) (k : Fin (F+1)) (b : Fin (B+1))
    (z : ChoiceAt x) (m : Fin (B+1)) :
    Operation (Pulse V) (Option (Tick V (StreamState V a))) (dispatchBits (Fintype.card V) a) →
      Ops V a F B
  | .halt o => commit k m o
  | .spend w t =>
    if w ≤ m.val then .go none w ⟨x,k,b,some (z,t,debit m w)⟩ else .halt none m.val
  | .ask p w ok next =>
    if w ≤ m.val then .ask p w (.read ok) (fun i => ⟨x,k,b,some (z,next i,debit m w)⟩)
    else .halt none m.val

/-- A flat table. The program counter and both balances are explicit.
The entry budget and token stay fixed until the table halts. -/
def code (F B : ℕ) : Flat (Instruction V (PairSlot V a)) V (Frame V a F B)
  | ⟨x,k,b,none⟩ =>
    if k.val = 0 then .halt (some false) 0
    else startOp (streamDraw x) (r.enter x (debit k 1) b)
  | ⟨x,k,b,some (z,s,m)⟩ =>
    localOp x k b z m ((r.table x (balance V b.val) z).step s)

def invariant : Frame V a F B → Prop
  | ⟨_,_,b,none⟩ => b.val < budgetRange V
  | ⟨x,_,b,some (z,s,m)⟩ =>
    b.val < budgetRange V ∧ offered (streamDraw x) z ∧
      (r.table x (balance V b.val) z).Residual b.val s m.val

def bank : Frame V a F B → ℕ
  | ⟨_,_,b,none⟩ => b.val
  | ⟨_,_,_,some (_,_,m)⟩ => m.val

/-- Allow two free operations per tick, including its start. Each paid
power can save four credits for the next boundary and pay for a step. -/
def credit (φ : StreamState V a → ℕ) : Frame V a F B → ℕ
  | ⟨x,_,_,none⟩ => 2*φ x + 3
  | ⟨x,_,b,some (_,_,m)⟩ => 2*φ x + 2 + 4*(b.val-m.val)

/-- Only the continuation at the next boundary is external to the
table. This also covers boundary tests that veto the next tick. -/
def future (q : ℕ → StreamState V a → ℕ → Flat.Output V) : Frame V a F B → Flat.Output V
  | ⟨x,k,b,none⟩ => q k.val x b.val
  | ⟨x,k,b,some (z,s,m)⟩ =>
    (r.table x (balance V b.val) z).suffix (q k.val) s m.val

def value : Frame V a F B → Flat.Output V := r.future (Scribe.drive r.step)

end PathPrinting.Forest.Dispatch
