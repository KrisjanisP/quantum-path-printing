module

public import PathPrinting.PhysicalMeter

@[expose] public section
noncomputable section
namespace PathPrinting.Forest
open Physical

variable {V A : Type} [Fintype V] [Fintype A] {G : SimpleGraph V} {s t : V} {a D r l : ℕ}
  {hr : G.Reachable s t} {price : ℕ → ℝ}
  {P : ClockProgram (Classical.choice hr) a (fun _ => slotCapacity D)}
  {U : P.Engines} {E : P.Devices (Nat.clog 2 D)} {S : Ports G (Nat.clog 2 D)}
  {label : V ↪ Word (Nat.clog 2 (Fintype.card V))}
  {B : Adapter V A (Nat.clog 2 D) r l} {O : A → Word r}

/-- Every row gets the same raw oracle, with local controls chosen for
that row. `Room` includes the coin, raw address and all reply wires.
`Tariff.raw` isolates the ordinary XOR query allowance. -/
def Metered (price : ℕ → ℝ) (h : P.Fitted S label E) (hd : P.Priced U)
    (hb : B.Supplies O S) :=
  let n := Fintype.card V
  let u := Nat.clog 2 n
  let M := 2*D*n
  (∀ x, (P.code x).Room (Nat.clog 2 D) A u r l (E x)) ∧
    ∀ (m : Scratch u) (K : ℕ), K ≤ n →
      Flat.Safe (h.step hd hb) (limit n a K M) (scaleLoad P.machine K M,m) (powerCutoff n K M) ∧
      ∀ Q : Tariff, RunPrice hr D P price (Q.rate u l) K (h.run hd hb Q m K M)

theorem ClockProgram.Fitted.metered (h : P.Fitted S label E) (hd : P.Priced U)
    (hb : B.Supplies O S) (hA : Fintype.card A ≤ 2^(2*Nat.clog 2 (Fintype.card V)))
    (hD : D ≤ Fintype.card V) (ha : a+22 ≤ Nat.clog 2 (Fintype.card V))
    (hc : ScaleCompiled P.machine hr (fun _ => slotCapacity D))
    (hw : ∑ _ : V, slotCapacity D ≤ 2*(Fintype.card V)^2)
    (hp : ScalePrice P.machine G s t D price) : Metered price h hd hb := by
  refine ⟨fun x => (h x).room _ _ hA (storedScale_le P.key x) ha,?_⟩
  intro m K hk
  have hl (Q : Tariff) :=
    ClockProgram.meter_price (h.charge_le hd ha hw Q l) hD hc hp K hk
  refine ⟨((h.threads hd hb .raw).safe_iff _ _ _ _).mpr (hl .raw).1,?_⟩
  intro Q
  rw [h.run_eq]
  exact (hl Q).2

theorem Metered.queries {h : P.Fitted S label E} {hd : P.Priced U} {hb : B.Supplies O S}
    (hm : Metered price h hd hb) (m : Scratch (Nat.clog 2 (Fintype.card V)))
    {K : ℕ} (hk : K ≤ Fintype.card V) :
    RunPrice hr D P price (6*(l+1)) K (h.run hd hb .raw m K (2*D*Fintype.card V)) := by
  have hq := (hm.2 m K hk).2 Tariff.raw
  rw [Tariff.raw_rate] at hq
  exact hq

end PathPrinting.Forest
