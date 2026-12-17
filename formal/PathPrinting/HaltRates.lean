module

public import PathPrinting.LocalGate
public import PathPrinting.LocalRun
public import PathPrinting.LocalMass
public import PathPrinting.LocalFinish
public import PathPrinting.FreshLimit
public import PathPrinting.FreshTree
public import PathPrinting.FreshPrice
public import PathPrinting.LimitLaw

@[expose] public section
namespace PathPrinting.Hidden
open Physical Deferred
variable {K n T D : ℕ} {H B C S : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Fintype B]

/-- Forest lower bounds. Count only runs halting with a simple path
within T queries on each promised input. There is no bound on local
time, control size or workspace dimension. A single program may know
n, K, D and the two terminal names before the graph is chosen. -/
theorem halt_rates (hn : 2 ≤ n) (hl : 16*Real.logb 2 n ≤ K) (hk : K < n) (hd : 3 ≤ D) :
    (∀ m : Machine (Request n 2) (Neighbor n) H B C (Fin n),
      AnyLists hk (m.probability T) → Real.sqrt ((n:ℝ)*K) ≤ 4608*T) ∧
    (∀ s : Clerk (Request n 2) (Neighbor n) S (Fin n),
      AnyLists hk (s.probability T) → n ≤ 3072*T) ∧
    (∀ m : Machine (Request n (width D)) (Reply n (width D)) H B C (Fin n),
      AnySlots hk D (m.probability T) → Real.sqrt ((n:ℝ)*D*K) ≤ 9216*T) ∧
    (∀ s : Clerk (Request n (width D)) (Reply n (width D)) S (Fin n),
      AnySlots hk D (s.probability T) → n*D ≤ 6144*T) ∧
    (∀ m : Machine (Fin n × Fin n) (Word 1) H B C (Fin n),
      AnyMatrix hk (m.probability T) → (n:ℝ)*Real.sqrt K ≤ 6967296*T) ∧
    (∀ s : Clerk (Fin n × Fin n) (Word 1) S (Fin n),
      AnyMatrix hk (s.probability T) → n^2 ≤ 3145728*T) := by
  obtain ⟨l₁,l₂,s₁,s₂,m₁,m₂⟩ := limit_rates (T := T) hn hl hk hd
  exact ⟨fun m h => l₁ _ (fun j => .byPress (m.press j)) (h.transfer (m.simulate T)),
    fun s h => l₂ _ (h.transfer (s.achieved T)),
    fun m h => s₁ _ (fun j => .byPress (m.press j)) (h.transfer (m.simulate T)),
    fun s h => s₂ _ (h.transfer (s.achieved T)),
    fun m h => m₁ _ (fun j => .byPress (m.press j)) (h.transfer (m.simulate T)),
    fun s h => m₂ _ (h.transfer (s.achieved T))⟩

/-- Physical answer words, allowing arbitrary initial target contents.
The degree query is available on both kinds of lists; the matrix
interface exposes just an adjacency bit. -/
theorem halt_xor {W : Type} [Fintype W] {w : ℕ}
    (hn : 2 ≤ n) (hl : 16*Real.logb 2 n ≤ K) (hk : K < n) (hd : 3 ≤ D) :
    (∀ (m : Machine (Request n 2) (Neighbor n) (Device W w) B C (Fin n)) code,
      AnyLists hk ((m.wire code).probability T) → Real.sqrt ((n:ℝ)*K) ≤ 4608*T) ∧
    (∀ (m : Machine (Request n (width D)) (Reply n (width D)) (Device W w) B C (Fin n)) code,
      AnySlots hk D ((m.wire code).probability T) → Real.sqrt ((n:ℝ)*D*K) ≤ 9216*T) ∧
    (∀ (m : Machine (Fin n × Fin n) (Word 1) (Device W w) B C (Fin n)) code,
      AnyMatrix hk ((m.wire code).probability T) → (n:ℝ)*Real.sqrt K ≤ 6967296*T) := by
  obtain ⟨l,_,s,_,m,_⟩ := halt_rates (H := Device W w) (B := B) (C := C) (S := Unit)
    (T := T) hn hl hk hd
  exact ⟨fun p code => l (p.wire code),fun p code => s (p.wire code),fun p code => m (p.wire code)⟩

end PathPrinting.Hidden
