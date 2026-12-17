module

public import PathPrinting.ClockReading
public import PathPrinting.PulsePacket
public import PathPrinting.ProbeWidth

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

open SimpleGraph Terminal Schedule
open scoped GraphFlow
variable {V : Type} [Fintype V] {G F : SimpleGraph V} {s t : V} {a T u : ℕ}
  {p : G.Walk s t} {c : V → ℕ} {A : Search F}

abbrev clockRows (p : G.Walk s t) (a : ℕ) (c : V → ℕ) (T : Option ℕ) :=
  Packet V (clockPrice p a c T)

/-- Every row on the full product menu has an implementation using
the current site, even when the calibration or the search goes wrong. -/
theorem Site.edge_menu (l : Site (scheme p T a) c A) (n k : ℕ)
    (i : (A.edgeMenu n k).Index) :
    clockRows p a c (some T) _ (A.drawLaw n k i) ((A.edgeMenu n k).price i) := by
  rcases i with t | ⟨j,r⟩
  · exact Packet.row _ _ n _ ⟨.test l t.2⟩ (A.testSteps_pos t.2)
  · exact Packet.edge A j.2 ⟨.edge l j.2⟩

theorem Site.label_menu {I : Type} (l : Site (scheme p T a) c A)
    (q : I → LabelTask V (Direction.width (Fintype.card V))) (n : ℕ)
    (hq : ∀ i, A.TaskShape (vertexLabels V) (q i))
    (i : A.LabelSlot I (Direction.width (Fintype.card V))) :
    clockRows p a c (some T) _ (A.labelDraw q n i) (A.slotPrice n i.2) := by
  rw [A.slotPrice_mul]
  exact Packet.row (A.labelMean q i) (A.label_range q i) n _
    ⟨.label l (q i.1) i.2 (hq i.1)⟩ (A.slotPrice_pos i.2)

theorem clock_scale (p : G.Walk s t) (a : ℕ) (c : V → ℕ) (δ : ℝ)
    (hu : 20 ≤ u) (hb : scaleCap (Fintype.card V) ≤ 2*u)
    (hj : terminalIndex (Fintype.card V) ≤ 4*u) :
    let n := Fintype.card V
    FixedCall V (scaleCall G s t c n (2*n^2) δ) u (clockRows p a c none) := by
  intro n
  let J := terminalIndex n
  let k := trials (Scales n) J δ
  refine probe_fixed_for _ _ _ _ _ J k _ (scaleScan n J k) (probeSlack J k _)
    (scaleScan_once n J k) (scaleScan_spec n J k) hu
    (fun W => (scaleScan_size n J k W).mono (probe_sizes hu hb hj).2) ?_
  intro i
  exact Packet.row _ _ k _ ⟨.scale i.1 i.2⟩ (steps_pos _ (tick_ge _))

theorem clock_root (p : G.Walk s t) (T a : ℕ) (σ : Fin 1 → (scheme p T a).Seeds)
    (c : V → ℕ) (δ : ℝ) (hu : 20 ≤ u) (hj : terminalIndex (Fintype.card V) ≤ 4*u)
    (hd : ∃ k : ℕ, T = 2^k) (hs : ∀ j, (scheme p T a).Source (σ j)) :
    let n := Fintype.card V
    FixedCall V (rootCall (scheme p T a) σ c T n (2*n^2) δ) u (clockRows p a c (some T)) := by
  intro n
  let J := terminalIndex n
  let k := trials (Fin 1) J δ
  refine probe_fixed_for _ _ _ _ _ J k _ (rootScan J k) (probeSlack J k _) (rootScan_once J k)
    (rootScan_spec J k) hu
    (fun W => (rootScan_size J k W).mono (probe_sizes hu (Nat.zero_le _) hj).1) ?_
  intro i
  exact Packet.row _ _ k _ ⟨.root T (σ i.1) i.2 ⟨hs i.1,hd⟩⟩ (steps_pos _ (tick_ge _))

end PathPrinting.Forest
