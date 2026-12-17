module

public import PathPrinting.DevicePlans
public import PathPrinting.PulseSteps

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

open CutPlan Direction
variable {V A : Type} [Fintype V] {G : SimpleGraph V} {s t : V} {u d m : ℕ}

/-- Fixed parameters, including the available budget. The transition
table is not uniform in the graph. The width counts the bits retained
between operations, not the cost or scratch of evaluating an operation. -/
def LocalMachine (V : Type) [Fintype V] (p : Paid A) (m d : ℕ) :=
  ∃ M : Plan (Pulse V) (Option A) d, M.Fast (p.timeout m) m

theorem local_machine {p : Paid A} {r : Recipe (WalkDraw V) A}
    (h : r.LocalPlan p m d) (hu : 1 ≤ u) (hv : Fintype.card V ≤ 2^u)
    (hm : m < 2^(400*u)) : LocalMachine V p m (d+802*u) := by
  obtain ⟨hl,hw,hz,hc⟩ := pulse_space h.1 h.2.2 hu hv hm
  rw [LocalMachine,← h.2.1,← hl]
  exact pulse_plan hc hw hz

theorem FixedCall.machine {p : Paid A} (h : FixedCall V p u)
    (hu : 1 ≤ u) (hv : Fintype.card V ≤ 2^u) (hm : m < 2^(400*u)) :
    LocalMachine V p m (1712*u) := by
  obtain ⟨_,_,ht⟩ := h
  rw [show 1712*u = 910*u+802*u by omega]
  exact local_machine (ht m hm) hu hv hm

namespace CutPlan.Meter
variable {Q : CutPlan G} {r L : ℕ}

structure Machines (D : Meter Q r L) (m d : ℕ) : Prop where
  edge : ∀ i K x P a b, LocalMachine V (D.edge i K x P a b) m d
  estimate : ∀ i K x, LocalMachine V (D.estimate i K x) m d
  read : ∀ i K x a, LocalMachine V (D.read i K x a) m d
  tag : ∀ i K x y z U B, LocalMachine V (D.tag i K x y z U B) m d

theorem LocalCalls.machines {D : Meter Q r L} (h : D.LocalCalls u (WalkDraw V) unrestricted)
    (hu : 1 ≤ u) (hv : Fintype.card V ≤ 2^u) (hm : m < 2^(400*u)) :
    D.Machines m (1712*u) :=
  ⟨fun i K x P a b => (h.edge i K x P a b ()).machine hu hv hm,
   fun i K x => (h.estimate i K x ()).machine hu hv hm,
   fun i K x a => (h.read i K x a ()).machine hu hv hm,
   fun i K x y z U B => (h.tag i K x y z U B ()).machine hu hv hm⟩

end CutPlan.Meter

/-- Every fixed invocation, even after errors, has a finite table over
single readings and positive reservations. Use `Plan.Fast.trips` to
recover all supported trips and the per-trip bill-plus-one step bound. -/
theorem device_machines (p : G.Walk s t) (T a : ℕ) (hT : T ≤ 8*Fintype.card V)
    (hn : 2 ≤ Fintype.card V) (ha : a+20 ≤ Nat.clog 2 (Fintype.card V))
    (D : Meter (scheme p T (a+3)) (width (Fintype.card V))
      (SeedWalk.trials (confidence (Fintype.card V) (a+3))))
    (hδ : D.δ = 1/(Fintype.card V:ℝ)^(a+128))
    {K M : ℕ} (hk : K ≤ Fintype.card V) (hM : M ≤ 2*(Fintype.card V)^2)
    (hm : m ≤ powerCutoff (Fintype.card V) K M) :
    D.Machines m (1712*Nat.clog 2 (Fintype.card V)) :=
  (device_plans p T a hT hn ha D hδ).machines (by omega) (Nat.le_pow_clog (by decide) _)
    (hm.trans_lt (powerCutoff_bits (by omega) hk hM))

end PathPrinting.Forest
