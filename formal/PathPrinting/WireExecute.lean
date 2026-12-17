module

public import PathPrinting.WireStep
public import PathPrinting.BitMachine

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.ClockProgram

variable {V : Type} [Fintype V] {G : SimpleGraph V} {s t : V} {p : G.Walk s t}
  {a : ℕ} {c : V → ℕ}

def extra (P : ClockProgram p a c) (A : P.Engines) (x : Store V a) :=
  (P.code x).extra (A x)

namespace Priced
variable {P : ClockProgram p a c} {A : P.Engines} (h : P.Priced A)

def issue (y : Work V a) := (P.code y.1).issue _ (A y.1) (h y.1) y.2
def wireStep : Flat (Instruction V (PairSlot V a)) V (Work V a) := fun y => (h.issue y).1
def overhead (y : Work V a) := (h.issue y).2

theorem wire_threads : Flat.Threads P.machine.next (P.extra A) h.wireStep h.overhead :=
  fun x m => (P.code x).issue_eq (A x) (h x) m

theorem wire_steps (k : ℕ) (y : Work V a) :
    Flat.assess h.wireStep h.overhead k y = Flat.assess P.machine.next (P.extra A) k y.1 :=
  h.wire_threads.assess_eq k y.1 y.2

def wireRun (m : Scratch (Nat.clog 2 (Fintype.card V))) (K M : ℕ) :=
  Flat.assess h.wireStep h.overhead (limit (Fintype.card V) a K M) (scaleLoad P.machine K M,m)

theorem wireRun_eq (m : Scratch (Nat.clog 2 (Fintype.card V))) (K M : ℕ) :
    h.wireRun m K M = P.meter (P.extra A) K M :=
  h.wire_steps _ (scaleLoad P.machine K M,m)

include h in
theorem wire_space (ha : a+22 ≤ Nat.clog 2 (Fintype.card V))
    (hc : ∑ v, c v ≤ 2*(Fintype.card V)^2) (x : Store V a) :
    (P.code x).Wired (Nat.clog 2 (Fintype.card V)) (A x) ∧
      P.extra A x ≤ wireRate (Nat.clog 2 (Fintype.card V))*Flat.debit (P.machine.next x) :=
  (h x).wired (storedScale_le P.key x) ha hc

end Priced
end PathPrinting.Forest.ClockProgram
