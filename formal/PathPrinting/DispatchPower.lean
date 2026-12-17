module

public import PathPrinting.DispatchControl
public import PathPrinting.DispatchCount

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

open SimpleGraph Terminal Scribe
variable {V : Type} [Fintype V] {G : SimpleGraph V} {s t : V} {a K M : ℕ}

namespace Dispatch

/-- Instructions here are positive-price table operations, table halts,
and optional head draws. This does not price deterministic table lookup. -/
structure Accounting (r : Dispatch V a) (K M : ℕ) : Prop where
  encode : Nonempty (Live V a K M ↪ Register (dispatchWidth a * Nat.clog 2 (Fintype.card V)))
  exactTrace : ∀ z, z ∈ (r.run K M).support ↔ ∃ j n, r.Trace K M z j n
  bound : ∀ z j n, r.Trace K M z j n →
    z.2 ≤ powerCutoff (Fintype.card V) K M ∧ z.1.2.length ≤ j ∧
      j ≤ min (streamFuel (Fintype.card V)) (2*z.2 + 4*attempts (Fintype.card V) (a+2)+2) ∧
      n ≤ 5*z.2 + 8*attempts (Fintype.card V) (a+2)+4

theorem Realizes.accounting {hr : G.Reachable s t} {c : V → ℕ} {r : Dispatch V a}
    (h : r.Realizes hr c) (ha : a+22 ≤ Nat.clog 2 (Fintype.card V))
    (hk : K ≤ Fintype.card V) (hM : M ≤ 2*(Fintype.card V)^2) :
    r.Accounting K M := by
  have hu : 20 ≤ Nat.clog 2 (Fintype.card V) := by omega
  exact ⟨live_bits (Classical.choice hr) a K M ha hk hM,h.trace_iff hu hk hM,
    fun _ _ _ l => h.counts (powerCutoff_bits hu hk hM) l⟩

end Dispatch

theorem vertices_two (hne : s ≠ t) : 2 ≤ Fintype.card V := by
  have h : Function.Injective (fun b : Bool => if b then s else t) := by
    intro x y
    cases x <;> cases y <;> simp [hne,hne.symm]
  simpa using Fintype.card_le_of_injective _ h

/-- The same single-reading tables serve every admissible distance and
volume bound. They are nonuniform in the fixed graph and input data. -/
theorem dispatch_power (hG : G.IsAcyclic) (hr : G.Reachable s t) (hne : s ≠ t)
    (c : V → ℕ) (hc : ∀ v, 1 ≤ c v) (hp : ∀ v, ports G v ≤ c v)
    (hw : ∑ v, c v ≤ 2*(Fintype.card V)^2)
    (a : ℕ) (ha : a+22 ≤ Nat.clog 2 (Fintype.card V)) :
    let n := Fintype.card V
    ∃ r : Dispatch V a, r.Realizes hr c ∧
      ∀ K M, K ≤ n → M ≤ 2*n^2 →
        r.Accounting K M ∧ Paid.Bound (r.run K M) (powerCutoff n K M) ∧
        (G.dist s t ≤ K → volume G s c ≤ M →
          Paid.Meets (r.run K M) (Printed G s t)
            (powerRate n * Real.sqrt ((G.dist s t:ℝ)*volume G s c)) (1/(n:ℝ)^a)) := by
  obtain ⟨r,h⟩ := dispatcher hr a c (vertices_two hne) ha
  refine ⟨r,h,fun K M hk hm => ⟨h.accounting ha hk hm,?_⟩⟩
  rw [h.run_eq (by omega) hk hm]
  exact ⟨stream_cap _ _ _ _ _,fun hK hM =>
    (stream_power hG hr hne c hc hp hw a ha hK hk hM hm).2.2⟩

end PathPrinting.Forest
