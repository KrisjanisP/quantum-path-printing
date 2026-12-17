module

public import PathPrinting.BranchRates
public import PathPrinting.BranchCode
public import PathPrinting.TossRates

@[expose] public section
namespace PathPrinting.Hidden
open Physical Deferred
variable {K n T D : ℕ} {H B C W : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] [Fintype B] [Fintype W] {w : ℕ}

/-- Measured and classical printers, with at most T adaptive queries.
The quantum local operations can depend on previous measurement outcomes.
The dimension, controller and finite outcome alphabet are unrestricted. -/
theorem print_rates (hn : 2 ≤ n) (hl : 16*Real.logb 2 n ≤ K) (hk : K < n) (hd : 3 ≤ D) :
    (∀ p : Press (Request n 2) (Neighbor n) H B C (Fin n),
      PrintsLists hk (p.Wins T) → Real.sqrt ((n:ℝ)*K) ≤ 4608*T) ∧
    (∀ s : Toss (Request n 2) (Neighbor n) (Fin n) T,
      PrintsLists hk s.Wins → n ≤ 3072*T) ∧
    (∀ p : Press (Request n (width D)) (Reply n (width D)) H B C (Fin n),
      PrintsSlots hk D (p.Wins T) → Real.sqrt ((n:ℝ)*D*K) ≤ 9216*T) ∧
    (∀ s : Toss (Request n (width D)) (Reply n (width D)) (Fin n) T,
      PrintsSlots hk D s.Wins → n*D ≤ 6144*T) ∧
    (∀ p : Press (Fin n × Fin n) (Word 1) H B C (Fin n),
      PrintsMatrix hk (p.Wins T) → (n:ℝ)*Real.sqrt K ≤ 6967296*T) ∧
    (∀ s : Toss (Fin n × Fin n) (Word 1) (Fin n) T,
      PrintsMatrix hk s.Wins → n^2 ≤ 3145728*T) :=
  ⟨Press.list_bound hn hl,Toss.list_bound hn hl,Press.slots_bound hn hl hd,
    Toss.slots_bound hn hl hd,Press.matrix_bound hn hl,Toss.matrix_bound hn hl⟩

/-- Specialization to XORing any fixed encoding of the returned value
into an arbitrary (possibly nonblank) target in superposition. -/
theorem xor_rates (hn : 2 ≤ n) (hl : 16*Real.logb 2 n ≤ K) (hk : K < n) (hd : 3 ≤ D) :
    (∀ (p : Press (Request n 2) (Neighbor n) (Device W w) B C (Fin n)) code,
      PrintsLists hk ((p.wire code).Wins T) → Real.sqrt ((n:ℝ)*K) ≤ 4608*T) ∧
    (∀ (p : Press (Request n (width D)) (Reply n (width D)) (Device W w) B C (Fin n)) code,
      PrintsSlots hk D ((p.wire code).Wins T) → Real.sqrt ((n:ℝ)*D*K) ≤ 9216*T) ∧
    (∀ (p : Press (Fin n × Fin n) (Word 1) (Device W w) B C (Fin n)) code,
      PrintsMatrix hk ((p.wire code).Wins T) → (n:ℝ)*Real.sqrt K ≤ 6967296*T) := by
  obtain ⟨l,_,s,_,m,_⟩ := print_rates (H := Device W w) (B := B) (C := C) (T := T) hn hl hk hd
  exact ⟨fun p code => l (p.wire code),fun p code => s (p.wire code),fun p code => m (p.wire code)⟩

end PathPrinting.Hidden
