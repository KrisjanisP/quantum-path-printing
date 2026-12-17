module

public import PathPrinting.BusRun
public import PathPrinting.MaskSpace

@[expose] public section
noncomputable section
namespace PathPrinting.Forest
open Physical

variable {n a D r l : ℕ} {G : SimpleGraph (Fin n)} {s t : Fin n}
  {hr : G.Reachable s t} {price : ℕ → ℝ} {δ : ℝ} {A : Type} [Fintype A] [DecidableEq A]
  {P : ClockProgram (Classical.choice hr) a (fun _ => slotCapacity D)}
  {U : P.Engines} {E : P.Devices (Nat.clog 2 D)} {S : Ports G (Nat.clog 2 D)}
  {B : Adapter (Fin n) A (Nat.clog 2 D) r l} {O : A → Word r}

/-- Every register and every cap, including caps smaller than the distance.
The cap lower bound is used only for the good event in `LedgerPrice`. -/
def RunModel (price : ℕ → ℝ) (δ : ℝ) (h : P.Fitted S (indexLabel (naming n)) E)
    (hd : P.Priced U) (hb : B.Supplies O S) {ha : a+22 ≤ Nat.clog 2 (Fintype.card (Fin n))}
    (W : P.BusTable E ha) :=
  let N := Fintype.card (Fin n)
  let u := Nat.clog 2 N
  let M := 2*D*N
  (∀ x, (P.code x).Room (Nat.clog 2 D) A u r l (E x)) ∧
    ∀ (Q : Tariff) (m : Scratch u) (K : ℕ), K ≤ N →
      let k := limit N a K M
      let y := (scaleLoad P.machine K M,m)
      Flat.Safe (W.next h hd hb) k y (powerCutoff N K M) ∧
        LedgerPrice hr D P price l K Q δ (W.ledger h hd hb Q k y)

theorem Metered.runModel {h : P.Fitted S (indexLabel (naming n)) E}
    {hd : P.Priced U} {hb : B.Supplies O S} (hm : Metered price h hd hb)
    (ha : a+22 ≤ Nat.clog 2 (Fintype.card (Fin n)))
    (hc : ∑ _ : Fin n, slotCapacity D ≤ 2*(Fintype.card (Fin n))^2)
    (he : 1/(Fintype.card (Fin n):ℝ)^a ≤ δ) (W : P.BusTable E ha) :
    RunModel price δ h hd hb W := by
  refine ⟨hm.1,fun Q m K hk => ?_⟩
  obtain ⟨hs,hp⟩ := hm.traced.ledger ha hc Q m hk
  dsimp only
  rw [W.next_eq,W.ledger_eq]
  exact ⟨hs,hp.weaken he⟩

/-- Information fixed before choosing the raw encoding. The measurement
heads and their words can depend on the input ports. Neither the heads
nor the controller can depend on the subsequent scratch or price choice. -/
def PreparedProgram (hr : G.Reachable s t) (D : ℕ)
    (P : ClockProgram (Classical.choice hr) a (fun _ => slotCapacity D)) :=
  let N := Fintype.card (Fin n)
  let u := Nat.clog 2 N
  let c := fun _ : Fin n => slotCapacity D
  (∃ g : Dispatch (Fin n) a, g.Realizes hr c ∧ P.machine = g.withScale P.key) ∧
    ScaleCompiled P.machine hr c ∧ (∀ x, (P.code x).Limited (2*D*N)) ∧
    Fintype.card (Work (Fin n) a) = 2^((dispatchWidth a+938)*u) ∧
    pairWidth N a ≤ tapeWidth (a+5)*u ∧
    Fintype.card (MaskScanSpace N a) ≤ 2^((3*a+133)*u)

def NumberedProgram (hr : G.Reachable s t) (a D : ℕ) (price : ℕ → ℝ) (δ : ℝ) :=
  let N := Fintype.card (Fin n)
  let u := Nat.clog 2 N
  let j := Nat.clog 2 D
  ∃ (ha : a+22 ≤ u) (P : ClockProgram (Classical.choice hr) a (fun _ => slotCapacity D))
      (U : P.Engines) (hd : P.Priced U),
    PreparedProgram hr D P ∧
    ∀ S : Ports G j, ∃ (E : P.Devices j) (h : P.Fitted S (indexLabel (naming n)) E),
      ∃ W : P.BusTable E ha,
        ∀ {A : Type} [Fintype A] [DecidableEq A] {r l : ℕ}
          {B : Adapter (Fin n) A j r l} {O : A → Word r}
          (hb : B.Supplies O S), Fintype.card A ≤ 2^(2*u) → RunModel price δ h hd hb W

theorem PhysicalSlots.numbered (hp : PhysicalSlots hr a D price)
    (hd : 0 < D) (hD : D ≤ Fintype.card (Fin n))
    (ha : a+22 ≤ Nat.clog 2 (Fintype.card (Fin n)))
    (he : 1/(Fintype.card (Fin n):ℝ)^a ≤ δ) :
    NumberedProgram hr a D price δ := by
  obtain ⟨P,U,hu,hg,hc,hl,hw,hf⟩ := hp
  have hv : ∑ _ : Fin n, slotCapacity D ≤ 2*(Fintype.card (Fin n))^2 := by
    apply (slot_total (Fin n) (hd.trans_le hD) hd).2.trans
    rw [sq,← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hD)
  refine ⟨ha,P,U,hu,⟨hg,hc,hl,hw,pairWidth_le (Classical.choice hr) ha,
    maskScanSpace_le _ _ ha⟩,?_⟩
  intro S
  obtain ⟨E,h,hm⟩ := hf S (indexLabel (naming n))
  obtain ⟨W⟩ := (h.numbered ha).table
  exact ⟨E,h,W,fun hb hA => (hm hb hA).runModel ha hv he W⟩

def NumberedSlots (hr : G.Reachable s t) (a D : ℕ) (price : ℕ → ℝ) (δ : ℝ)
    (S : Ports G (Nat.clog 2 D)) (B : Adapter (Fin n) A (Nat.clog 2 D) r l)
    (O : A → Word r) :=
  ∃ (ha : a+22 ≤ Nat.clog 2 (Fintype.card (Fin n))) (hb : B.Supplies O S)
      (P : ClockProgram (Classical.choice hr) a (fun _ => slotCapacity D))
      (U : P.Engines) (hd : P.Priced U)
      (E : P.Devices (Nat.clog 2 D)) (h : P.Fitted S (indexLabel (naming n)) E),
    PreparedProgram hr D P ∧ ∃ W : P.BusTable E ha, RunModel price δ h hd hb W

theorem NumberedProgram.plug (hp : NumberedProgram hr a D price δ)
    (hb : B.Supplies O S) (hA : Fintype.card A ≤ 2^(2*Nat.clog 2 (Fintype.card (Fin n)))) :
    NumberedSlots hr a D price δ S B O := by
  obtain ⟨ha,P,U,hd,hp,hf⟩ := hp
  obtain ⟨E,h,hn,hm⟩ := hf S
  exact ⟨ha,hb,P,U,hd,E,h,hp,hn,hm hb hA⟩

end PathPrinting.Forest
