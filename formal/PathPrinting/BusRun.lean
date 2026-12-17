module

public import PathPrinting.BusExperiment
public import PathPrinting.LedgerPrice

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.ClockProgram
open Physical

variable {n a D r l : ℕ} {G : SimpleGraph (Fin n)} {s t : Fin n}
  {p : G.Walk s t} {P : ClockProgram p a (fun _ => slotCapacity D)}
  {E : P.Devices (Nat.clog 2 D)} {ha : a+22 ≤ Nat.clog 2 (Fintype.card (Fin n))}
  {S : Ports G (Nat.clog 2 D)}

/-- One word table, shared across scratch, tariffs, adapters and caps. -/
def BusTable (P : ClockProgram p a (fun _ => slotCapacity D))
    (E : P.Devices (Nat.clog 2 D)) (ha : a+22 ≤ Nat.clog 2 (Fintype.card (Fin n))) :=
  { words : Store (Fin n) a → InputWord n a //
    busWidth (Fintype.card (Fin n)) a ≤
      (accessWidth (a+5)+3)*Nat.clog 2 (Fintype.card (Fin n)) ∧
    ∀ x, (P.code x).Numbered (storedScale_le P.key x) ha (words x) (E x) }

theorem Numbered.table (h : P.Numbered E ha) : Nonempty (P.BusTable E ha) := by
  obtain ⟨hw,w,h⟩ := h
  exact ⟨⟨w,hw,h⟩⟩

namespace BusTable
variable {A : Type} [DecidableEq A] {U : P.Engines}
  {B : Adapter (Fin n) A (Nat.clog 2 D) r l} {O : A → Word r}
  (W : P.BusTable E ha) (h : P.Fitted S (indexLabel (naming n)) E)
  (hd : P.Priced U) (hb : B.Supplies O S)

def issue (y : Work (Fin n) a) :=
  (P.code y.1).fromWord hb _ (hd y.1) _ (h y.1) (W.2.2 y.1) y.2

def next : Flat (Instruction (Fin n) (PairSlot (Fin n) a)) (Fin n) (Work (Fin n) a) :=
  fun y => (W.issue h hd hb y).1

theorem issue_eq (y : Work (Fin n) a) :
    W.issue h hd hb y = h.issueBoth hd hb y :=
  (P.code y.1).fromWord_eq hb _ (hd y.1) _ (h y.1) (W.2.2 y.1) y.2

theorem next_eq : W.next h hd hb = h.oracle hd hb :=
  funext fun y => congrArg Prod.fst (W.issue_eq h hd hb y)

end BusTable

namespace BusTable
variable {hr : G.Reachable s t}
  {C : ClockProgram (Classical.choice hr) a (fun _ => slotCapacity D)}
  {F : C.Devices (Nat.clog 2 D)} {U : C.Engines}
  {A : Type} [DecidableEq A] {B : Adapter (Fin n) A (Nat.clog 2 D) r l} {O : A → Word r}
  (W : C.BusTable F ha) (h : C.Fitted S (indexLabel (naming n)) F)
  (hd : C.Priced U) (hb : B.Supplies O S) (Q : Tariff)

def charges (y : Work (Fin n) a) : Charges :=
  let t := W.issue h hd hb y
  (t.2,C.charge U F Q l y.1,(C.code y.1).drawCount,Flat.writes t.1,1)

def ledger (k : ℕ) (x : Work (Fin n) a) :=
  Flat.tally (W.next h hd hb) (W.charges h hd hb Q) k x

theorem charges_eq : W.charges h hd hb Q = h.charges hd hb Q := by
  funext y
  have ht := (h.threads hd hb Q) y.1 y.2
  rw [Prod.mk.eta] at ht
  simp only [charges,issue_eq,Fitted.charges,ht.1]
  rfl

theorem ledger_eq (k : ℕ) (x : Work (Fin n) a) :
    W.ledger h hd hb Q k x = h.ledger hd hb Q k x := by
  rw [ledger,charges_eq,next_eq]
  rfl

end BusTable
end PathPrinting.Forest.ClockProgram
