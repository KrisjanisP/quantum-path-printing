module

public import PathPrinting.GuardWidth

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

open CutPlan Direction
variable {V : Type} [Fintype V] {G : SimpleGraph V} {s t : V}

/-- Every fixed traversal tick, from an arbitrary serialized cell and
including failed state decoding. No successful measurement, diameter
promise, or bound on the number of enabled positions is assumed. -/
theorem tick_machine (p : G.Walk s t) (T a : ℕ) (hT : T ≤ 8*Fintype.card V)
    (hn : 2 ≤ Fintype.card V) (ha : a+20 ≤ Nat.clog 2 (Fintype.card V))
    (D : Meter (scheme p T (a+3)) (width (Fintype.card V))
      (SeedWalk.trials (confidence (Fintype.card V) (a+3))))
    (hδ : D.δ = 1/(Fintype.card V:ℝ)^(a+128))
    {K M m : ℕ} (hk : K ≤ Fintype.card V) (hM : M ≤ 2*(Fintype.card V)^2)
    (hm : m ≤ powerCutoff (Fintype.card V) K M)
    (lim : Limits) (B : ℕ) (w : Bool) (z : Option (Cell V lim B)) :
    LocalMachine V (D.tick lim B w z) m ((a+11802)*Nat.clog 2 (Fintype.card V)) := by
  have h := device_plans p T a hT hn ha D hδ
  have hw := scheme_room p T a hT ha
  exact (h.restrict.tick hw lim B w z).machine (by omega) hw.vertices
    (hm.trans_lt (powerCutoff_bits hw.large hk hM))

end PathPrinting.Forest
