module

public import PathPrinting.PhysicalStep
public import PathPrinting.WireExecute

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.ClockProgram
open Physical

variable {V A : Type} [Fintype V] {G : SimpleGraph V} {s t : V} {p : G.Walk s t}
  {a j r l D : ℕ} {c : V → ℕ}

def Devices (P : ClockProgram p a c) (j : ℕ) := ∀ x, (P.code x).ModuleAt j

def Fitted (P : ClockProgram p a c) (S : Ports G j)
    (label : V ↪ Word (Nat.clog 2 (Fintype.card V))) (E : P.Devices j) :=
  ∀ x, (P.code x).Installed S label (E x)

theorem fit (P : ClockProgram p a (fun _ => slotCapacity D))
    (S : Ports G (Nat.clog 2 D)) (label : V ↪ Word (Nat.clog 2 (Fintype.card V)))
    (hne : s ≠ t) (hd : 0 < D) (hD : D ≤ Fintype.card V) (hp : ∀ v, ports G v ≤ D)
    (ha : a+22 ≤ Nat.clog 2 (Fintype.card V)) :
    ∃ E, P.Fitted S label E := by
  choose E hE using fun x => (P.code x).install S label hne hd hD hp
    (storedScale_le P.key x) ha
  exact ⟨E,hE⟩

def charge (P : ClockProgram p a c) (U : P.Engines) (E : P.Devices j)
    (Q : Tariff) (l : ℕ) (x : Store V a) :=
  (P.code x).tariff j Q l (U x) (E x)

namespace Fitted
variable {P : ClockProgram p a c} {U : P.Engines} {E : P.Devices j}
  {S : Ports G j} {label : V ↪ Word (Nat.clog 2 (Fintype.card V))}
  (h : P.Fitted S label E) (hd : P.Priced U)
  {B : Adapter V A j r l} {O : A → Word r} (hb : B.Supplies O S)

def applyAt (Q : Tariff) (y : Work V a) :=
  (P.code y.1).access Q label hb (U y.1) (hd y.1) (E y.1) (h y.1) y.2

/-- Execution is independent of the tariff. Only the cost observation
changes when projecting onto ordinary raw XOR counts alone. -/
def step : Flat (Instruction V (PairSlot V a)) V (Work V a) :=
  fun y => (h.applyAt hd hb .raw y).1

def bill (Q : Tariff) (y : Work V a) := (h.applyAt hd hb Q y).2

theorem step_eq : h.step hd hb = hd.wireStep := by
  funext y
  exact ((P.code y.1).access_eq .raw hb _ (hd y.1) _ (h y.1) y.2).2

theorem threads (Q : Tariff) :
    Flat.Threads P.machine.next (P.charge U E Q l) (h.step hd hb) (h.bill hd hb Q) := by
  rw [h.step_eq hd hb]
  intro x m
  exact ⟨((P.code x).access_eq Q hb _ (hd x) _ (h x) m).1,(hd.wire_threads x m).2⟩

def run (Q : Tariff) (m : Scratch (Nat.clog 2 (Fintype.card V))) (K M : ℕ) :=
  Flat.assess (h.step hd hb) (h.bill hd hb Q) (limit (Fintype.card V) a K M)
    (scaleLoad P.machine K M,m)

theorem run_eq (Q : Tariff) (m : Scratch (Nat.clog 2 (Fintype.card V))) (K M : ℕ) :
    h.run hd hb Q m K M = P.meter (P.charge U E Q l) K M :=
  (h.threads hd hb Q).assess_eq _ _ _

include h hd in
theorem charge_le (ha : a+22 ≤ Nat.clog 2 (Fintype.card V))
    (hc : ∑ v, c v ≤ 2*(Fintype.card V)^2) (Q : Tariff) (l : ℕ) (x : Store V a) :
    P.charge U E Q l x ≤ Q.rate (Nat.clog 2 (Fintype.card V)) l * Flat.debit (P.machine.next x) :=
  (h x).tariff_le (hd x) (storedScale_le P.key x) ha hc Q l

end Fitted
end PathPrinting.Forest.ClockProgram
