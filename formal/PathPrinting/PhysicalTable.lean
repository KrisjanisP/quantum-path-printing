module

public import PathPrinting.PhysicalSpace

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.ClockCommand
open Physical
open scoped GraphFlow
variable {V S A : Type} [Fintype V] {G : SimpleGraph V} {s t : V} {p : G.Walk s t}
  {a u j D : ℕ} {c : V → ℕ} {T : Option ℕ}

def ModuleAt (j : ℕ) : ClockCommand p a c T S → Type
  | .read z _ => z.Device j
  | _ => Unit

def Installed (P : Ports G j) (label : V ↪ Word u) :
    (q : ClockCommand p a c T S) → q.ModuleAt j → Prop
  | .read z _, b => ClockReading.Device.Valid (z := z) b P label
  | _, _ => True

def Room (j : ℕ) (A : Type) [Fintype A] (u r l : ℕ) :
    (q : ClockCommand p a c T S) → q.ModuleAt j → Prop
  | .read z _, b =>
    Fintype.card (Bool × A × ClockReading.Device.Basis (z := z) b r l) ≤ 2^(187*u + r*(l+1))
  | _, _ => True

def tariff (j : ℕ) (Q : Tariff) (l : ℕ) :
    (q : ClockCommand p a c T S) → q.Engine → q.ModuleAt j → ℕ
  | .read z _, d, b => b.deck.charge Q l (Ripple.total z.wordBits z.stages d.cost)
  | _, _, _ => 0

theorem install (q : ClockCommand p a (fun _ => slotCapacity D) T S)
    (P : Ports G (Nat.clog 2 D)) (label : V ↪ Word (Nat.clog 2 (Fintype.card V)))
    (hne : s ≠ t) (hd : 0 < D) (hD : D ≤ Fintype.card V) (hp : ∀ v, ports G v ≤ D)
    (ht : T.getD 0 ≤ 8*Fintype.card V) (ha : a+22 ≤ Nat.clog 2 (Fintype.card V)) :
    ∃ b : q.ModuleAt (Nat.clog 2 D), q.Installed P label b := by
  cases q with
  | read z => exact z.device P label hne hd hD hp ht ha
  | _ => exact ⟨(),trivial⟩

variable {P : Ports G j} {label : V ↪ Word (Nat.clog 2 (Fintype.card V))}
  {q : ClockCommand p a c T S} {d : q.Engine} {b : q.ModuleAt j}

theorem Installed.room [Fintype A] (h : q.Installed P label b) (r l : ℕ)
    (hA : Fintype.card A ≤ 2^(2*Nat.clog 2 (Fintype.card V)))
    (ht : T.getD 0 ≤ 8*Fintype.card V) (ha : a+22 ≤ Nat.clog 2 (Fintype.card V)) :
    q.Room j A (Nat.clog 2 (Fintype.card V)) r l b := by
  cases q with
  | read z => exact ClockReading.Device.Valid.width (z := z) h r l hA ht ha
  | _ => trivial

theorem Installed.tariff_le (h : q.Installed P label b)
    (hd : q.Priced (Nat.clog 2 (Fintype.card V)) d)
    (ht : T.getD 0 ≤ 8*Fintype.card V) (ha : a+22 ≤ Nat.clog 2 (Fintype.card V))
    (hc : ∑ v, c v ≤ 2*(Fintype.card V)^2) (Q : Tariff) (l : ℕ) :
    q.tariff j Q l d b ≤ Q.rate (Nat.clog 2 (Fintype.card V)) l * Flat.debit q.erase := by
  cases q with
  | read z => exact ClockReading.Device.Valid.charge (z := z) h hd ht ha hc Q l
  | _ => exact Nat.zero_le _

end PathPrinting.Forest.ClockCommand
