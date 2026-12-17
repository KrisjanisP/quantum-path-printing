module

public import PathPrinting.BitReading
public import PathPrinting.BitTrace

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

open scoped GraphFlow
variable {V S : Type} [Fintype V] {G : SimpleGraph V} {s t : V} {p : G.Walk s t}
  {a u : ℕ} {c : V → ℕ} {T : Option ℕ}

namespace ClockCommand

def Engine : ClockCommand p a c T S → Type
  | .read z _ => z.Engine
  | _ => Unit

def fee : (q : ClockCommand p a c T S) → q.Engine → ℕ
  | .read _ _, d => d.cost
  | _, _ => 0

def Priced (u : ℕ) : (q : ClockCommand p a c T S) → q.Engine → Prop
  | .read z _, d => z.Priced u d
  | _, _ => True

/-- Every scratch word is permitted at entry. Neither the old clock
nor the last computed numerator is supplied as a precondition. -/
def Executes (n : ℕ) : (q : ClockCommand p a c T S) → q.Engine → q.Encoding n → Prop
  | .read (μ := μ) (w := w) z _, d, e =>
    let L := z.readout
    ∀ m : Bits.Memory z.wordBits,
      Measures (d.unitary L.walk L.walk_norm m e) (L.ket z.clock e)
        (padRead e (L.read z.clock) L.null) μ ∧ w = 2^z.stages-1
  | _, _, _ => True

variable {q : ClockCommand p a c T S} {d : q.Engine}

theorem Priced.fee_le (h : q.Priced u d) :
    q.fee d ≤ bitRate u * Flat.debit q.erase := by
  cases q with
  | read z => exact ClockReading.Priced.cost (z := z) h
  | _ => exact Nat.zero_le _

theorem Priced.executes (h : q.Priced u d) {n : ℕ} (e : q.Encoding n) :
    q.Executes n d e := by
  cases q with
  | read z => exact fun m => ClockReading.Priced.measure (z := z) h m e
  | _ => trivial

theorem priced (q : ClockCommand p a c T S)
    (ht : T.getD 0 ≤ 8*Fintype.card V) (ha : a+22 ≤ Nat.clog 2 (Fintype.card V)) :
    ∃ d : q.Engine, q.Priced (Nat.clog 2 (Fintype.card V)) d := by
  cases q with
  | read z => exact z.engine ht ha
  | _ => exact ⟨(),trivial⟩

end ClockCommand

namespace ClockProgram

variable (P : ClockProgram p a c)

def Engines := ∀ x, (P.code x).Engine

def Priced (D : P.Engines) :=
  ∀ x, (P.code x).Priced (Nat.clog 2 (Fintype.card V)) (D x)

def fee (D : P.Engines) (x : Store V a) := (P.code x).fee (D x)

theorem priced (ha : a+22 ≤ Nat.clog 2 (Fintype.card V)) :
    ∃ D : P.Engines, P.Priced D := by
  choose D hD using fun x => (P.code x).priced (storedScale_le P.key x) ha
  exact ⟨D,hD⟩

variable {P} {D : P.Engines}

theorem Priced.fee_le (h : P.Priced D) (x : Store V a) :
    P.fee D x ≤ bitRate (Nat.clog 2 (Fintype.card V)) * Flat.debit (P.machine.next x) :=
  (h x).fee_le

theorem Priced.executes (h : P.Priced D) {n : ℕ} (E : P.Codes n) (x : Store V a) :
    (P.code x).Executes n (D x) (E x) :=
  (h x).executes (E x)

end ClockProgram
end PathPrinting.Forest
