module

public import PathPrinting.GramRates
public import PathPrinting.HitRates

@[expose] public section
namespace PathPrinting.Hidden
open Physical Deferred
variable {K n T D : ℕ}

/-- Closure version of all six rates. Each finite approximation may
use different work registers, measurements and local operations. The
bound T is fixed, even on the failure histories of each approximation. -/
theorem limit_rates (hn : 2 ≤ n) (hl : 16*Real.logb 2 n ≤ K) (hk : K < n) (hd : 3 ≤ D) :
    (∀ p : ℕ → (Request n 2 → Neighbor n) → PMF (List (Fin n)),
      (∀ j, Measured T (p j)) → PrintsLists hk (Approaches p) → Real.sqrt ((n:ℝ)*K) ≤ 4608*T) ∧
    (∀ s : ℕ → Toss (Request n 2) (Neighbor n) (Fin n) T,
      PrintsLists hk (Toss.Approves s) → n ≤ 3072*T) ∧
    (∀ p : ℕ → (Request n (width D) → Reply n (width D)) → PMF (List (Fin n)),
      (∀ j, Measured T (p j)) → PrintsSlots hk D (Approaches p) → Real.sqrt ((n:ℝ)*D*K) ≤ 9216*T) ∧
    (∀ s : ℕ → Toss (Request n (width D)) (Reply n (width D)) (Fin n) T,
      PrintsSlots hk D (Toss.Approves s) → n*D ≤ 6144*T) ∧
    (∀ p : ℕ → (Fin n × Fin n → Word 1) → PMF (List (Fin n)),
      (∀ j, Measured T (p j)) → PrintsMatrix hk (Approaches p) → (n:ℝ)*Real.sqrt K ≤ 6967296*T) ∧
    (∀ s : ℕ → Toss (Fin n × Fin n) (Word 1) (Fin n) T,
      PrintsMatrix hk (Toss.Approves s) → n^2 ≤ 3145728*T) :=
  ⟨fun _ => limit_list hn hl,Toss.limit_list hn hl,fun _ => limit_slots hn hl hd,
    Toss.limit_slots hn hl hd,fun _ => limit_matrix hn hl,Toss.limit_matrix hn hl⟩

end PathPrinting.Hidden
