module

public import PathPrinting.BitAction
public import PathPrinting.BitBudget

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

variable {V : Type} [Fintype V] {G : SimpleGraph V} {s t : V} {p : G.Walk s t}
  {a n : ℕ} {c : V → ℕ}

abbrev Work (V : Type) [Fintype V] (a : ℕ) :=
  Store V a × Scratch (Nat.clog 2 (Fintype.card V))

theorem work_card (V : Type) [Fintype V] (a : ℕ) :
    Fintype.card (Work V a) = 2^((dispatchWidth a+938)*Nat.clog 2 (Fintype.card V)) := by
  rw [Fintype.card_prod,scratch_card,Nat.add_mul,pow_add]
  simp [Store,Register]

namespace ClockProgram.Priced

variable {P : ClockProgram p a c} {A : P.Engines} (h : P.Priced A) (E : P.Codes n)

/-- Every continuing transition retains the scratch returned by the
current command. The first coordinate alone selects the next command. -/
def step (y : Work V a) :=
  (P.code y.1).perform _ n (A y.1) (h y.1) (E y.1) y.2

def next : Flat (Instruction V (PairSlot V a)) V (Work V a) := fun y => (h.step E y).1
def writes (y : Work V a) := (h.step E y).2

theorem threads : Flat.Threads P.machine.next (P.fee A) (h.next E) (h.writes E) :=
  fun x m => (P.code x).perform_eq (A x) (h x) (E x) m

theorem steps_eq (k : ℕ) (y : Work V a) :
    Flat.assess (h.next E) (h.writes E) k y = Flat.assess P.machine.next (P.fee A) k y.1 :=
  (h.threads E).assess_eq k y.1 y.2

theorem safe_iff (k : ℕ) (y : Work V a) (b : ℕ) :
    Flat.Safe (h.next E) k y b ↔ Flat.Safe P.machine.next k y.1 b :=
  (h.threads E).safe_iff k y.1 y.2 b

def execute (m : Scratch (Nat.clog 2 (Fintype.card V))) (K M : ℕ) :=
  Flat.assess (h.next E) (h.writes E) (limit (Fintype.card V) a K M)
    (scaleLoad P.machine K M,m)

theorem execute_eq (m : Scratch (Nat.clog 2 (Fintype.card V))) (K M : ℕ) :
    h.execute E m K M = P.bitRun A K M :=
  h.steps_eq E _ (scaleLoad P.machine K M,m)

end ClockProgram.Priced
end PathPrinting.Forest
