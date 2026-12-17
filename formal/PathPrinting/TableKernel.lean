module

public import PathPrinting.TableTicket
public import PathPrinting.BallRawAccess

@[expose] public section
noncomputable section
namespace PathPrinting.Balls
open Physical

variable {V U : Type} [Fintype V] {P : Settings} {b A r : ℕ} {α δ : ℝ}

/-- Between cycles the machine needs the two stacks, the remaining
invoice and the remaining fuel. The stream and counters are observations. -/
abbrev ConsoleState (V : Type) [Fintype V] (P : Settings) (b A : ℕ) (α : ℝ) (d : ℕ) :=
  Table.Work V A (baseRadius b α) (P.heightCap (Fintype.card V)) ×
    Fin (d+1) × Fin (cycleFuel b α d+1)

def consoleBits (b A : ℕ) (α : ℝ) (N d : ℕ) :=
  stackBits b A α N + (widthLog d + widthLog (cycleFuel b α d))

set_option synthInstance.maxSize 4096 in
structure Settings.Storage (P : Settings) (V : Type) [Fintype V] (b A : ℕ) (α : ℝ) : Prop where
  depth : P.heightCap (Fintype.card V) ≤ depthFactor A α * widthLog (Fintype.card V)
  memory : Fintype.card (Table.Work V A (baseRadius b α) (P.heightCap (Fintype.card V))) ≤
    2^stackBits b A α (Fintype.card V)
  counters : ∀ d, Fintype.card (ConsoleState V P b A α d) ≤
    2^consoleBits b A α (Fintype.card V) d

set_option synthInstance.maxSize 4096 in
theorem Settings.Sized.storage (hs : P.Sized b A α (Fintype.card V) δ)
    (hn : 1 ≤ Fintype.card V) (hb : 1 ≤ b) (hA : b ≤ A) (ha : 0 < α) (ha' : α ≤ 1) :
    P.Storage V b A α := by
  have hw := hs.stacks hn hb hA ha ha'
  refine ⟨Settings.depth_log hb hA ha ha' hs.dyadic _,hw,?_⟩
  intro d
  have hi (n : ℕ) : Fintype.card (Fin (n+1)) ≤ 2^widthLog n := by
    rw [Fintype.card_fin]
    exact Nat.le_pow_clog (by decide : 1 < 2) _
  rw [consoleBits,pow_add,pow_add]
  simpa only [ConsoleState,Fintype.card_prod] using
    Nat.mul_le_mul hw (Nat.mul_le_mul (hi d) (hi (cycleFuel b α d)))

variable [LinearOrder V] {c : V → ℕ} {w : ℕ}
  {R : Routes V U c w} {O : U → Word w} {B : Bank V c} {G : SimpleGraph V}

/-- The old and new implementations need only agree on the output
and debit. The new implementation has its own measured counters. -/
theorem Body.Delivers.rebuild {T : Body P G B R O r b A α} {s t : V} {K cap : ℕ}
    {Q : Prop} {M price : ℝ} (h : T.Delivers s t K M cap Q price δ)
    (hc : ∀ v, 0 < c v) (hr : 0 < r) (ha : 1 ≤ A)
    (E : P.Printer G B R O r b A α) :
    E.Delivers s t K M cap Q price δ := by
  apply E.deliver hc hr ha s t K M h.clock
  intro q
  rw [← h.audit.erase]
  exact (h.success q).send (fun _ x => x)

end PathPrinting.Balls
