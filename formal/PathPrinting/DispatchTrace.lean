module

public import PathPrinting.DispatchTrip
public import PathPrinting.DispatchRun
public import PathPrinting.StreamCredit

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Dispatch

open Scribe
variable {V : Type} [Fintype V] {G : SimpleGraph V} {s t : V} {a : ℕ}
  {hr : G.Reachable s t} {c : V → ℕ} {r : Dispatch V a}
  {m k K M : ℕ}

def run (r : Dispatch V a) (K M : ℕ) :=
  Scribe.drive r.step (streamFuel (Fintype.card V)) none (powerCutoff (Fintype.card V) K M)

def Trace (r : Dispatch V a) (K M : ℕ) (z : Page V) (ticks ops : ℕ) :=
  History r.Journey (streamFuel (Fintype.card V)) none
    (powerCutoff (Fintype.card V) K M) z ticks ops

theorem Realizes.prefix (h : r.Realizes hr c) (k : ℕ) (x : StreamState V a)
    (hm : m < budgetRange V) :
    Scribe.drive r.step k x m = (streamStep hr a c).limited k x m :=
  Scribe.drive_eq h.step k x hm

theorem Realizes.run_eq (h : r.Realizes hr c)
    (hu : 20 ≤ Nat.clog 2 (Fintype.card V)) (hk : K ≤ Fintype.card V)
    (hM : M ≤ 2*(Fintype.card V)^2) :
    r.run K M = streamProgram hr a c K M :=
  h.prefix _ _ (powerCutoff_bits hu hk hM)

theorem Realizes.trace_iff (h : r.Realizes hr c)
    (hu : 20 ≤ Nat.clog 2 (Fintype.card V)) (hk : K ≤ Fintype.card V)
    (hM : M ≤ 2*(Fintype.card V)^2) (z : Page V) :
    z ∈ (r.run K M).support ↔ ∃ j n, r.Trace K M z j n :=
  drive_support h.journeys _ _ (powerCutoff_bits hu hk hM) z

theorem Journey.more {x y : StreamState V a} {v : Option V} {w l : ℕ}
    (j : r.Journey x m (some (.inr (v,y))) w l)
    (h : r.Realizes hr c) (hm : m < budgetRange V) :
    (.inr (v,y),w) ∈ (streamStep hr a c x).support := by
  have hs := j.in_timeout h hm
  rw [Paid.timeout] at hs
  obtain ⟨⟨o,b⟩,ho,he⟩ := (PMF.mem_support_map_iff _ _ _).mp hs
  dsimp only at he
  split at he
  · simp only [Prod.mk.injEq,Option.some.injEq] at he
    rcases he with ⟨rfl,rfl⟩
    exact ho
  · simp at he

end PathPrinting.Forest.Dispatch
