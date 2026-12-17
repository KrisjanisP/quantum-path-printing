module

public import PathPrinting.PhysicalModel
public import PathPrinting.RawStep
public import PathPrinting.RawTable
public import PathPrinting.MatrixAdapter
public import PathPrinting.ListAdapter

@[expose] public section
noncomputable section
namespace PathPrinting.Forest
open Physical

variable {V A : Type} [Fintype V] [Fintype A] {G : SimpleGraph V} {s t : V} {a D r l : ℕ}
  {hr : G.Reachable s t} {price : ℕ → ℝ}

/-- A fixed graph and a concrete raw encoding. All devices are chosen
before the distance cap, tariff or initial classical scratch. -/
def RawSlots (hr : G.Reachable s t) (a D : ℕ) (price : ℕ → ℝ)
    (S : Ports G (Nat.clog 2 D)) (label : V ↪ Word (Nat.clog 2 (Fintype.card V)))
    (B : Adapter V A (Nat.clog 2 D) r l) (O : A → Word r) :=
  let n := Fintype.card V
  let u := Nat.clog 2 n
  let c := fun _ : V => slotCapacity D
  ∃ (hb : B.Supplies O S) (P : ClockProgram (Classical.choice hr) a c)
      (U : P.Engines) (hd : P.Priced U)
      (E : P.Devices (Nat.clog 2 D)) (h : P.Fitted S label E),
    (∃ g : Dispatch V a, g.Realizes hr c ∧ P.machine = g.withScale P.key) ∧
    ScaleCompiled P.machine hr c ∧
    (∀ x, (P.code x).Limited (2*D*n)) ∧ Fintype.card (Work V a) = 2^((dispatchWidth a+938)*u) ∧
    Metered price h hd hb

theorem PhysicalSlots.use {S : Ports G (Nat.clog 2 D)}
    {B : Adapter V A (Nat.clog 2 D) r l} {O : A → Word r}
    (h : PhysicalSlots hr a D price) (label : V ↪ Word (Nat.clog 2 (Fintype.card V)))
    (hb : B.Supplies O S) (hA : Fintype.card A ≤ 2^(2*Nat.clog 2 (Fintype.card V))) :
    RawSlots hr a D price S label B O := by
  obtain ⟨P,U,hd,hg,hc,hl,hw,hf⟩ := h
  obtain ⟨E,he,hm⟩ := hf S label
  exact ⟨hb,P,U,hd,E,he,hg,hc,hl,hw,hm hb hA⟩

theorem raw_slots (hG : G.IsAcyclic) (hr : G.Reachable s t) (hne : s ≠ t)
    (D : ℕ) (hd : 0 < D) (hD : D ≤ Fintype.card V) (hp : ∀ v, ports G v ≤ D)
    (a : ℕ) (ha : a+22 ≤ Nat.clog 2 (Fintype.card V))
    (S : Ports G (Nat.clog 2 D)) (label : V ↪ Word (Nat.clog 2 (Fintype.card V))) :
    RawSlots hr a D (slotPrice (Fintype.card V) D) S label
      (.direct label _) (S.raw label) :=
  (physical_slots hG hr hne D hd hD hp a ha).use label (Adapter.direct_supplies label S)
    (request_width (Nat.le_pow_clog (by decide) _) (Nat.clog_mono_right 2 hD))

theorem raw_list (hG : G.IsAcyclic) (hr : G.Reachable s t) (hne : s ≠ t)
    (D : ℕ) (hd : 0 < D) (hD : D ≤ Fintype.card V) (hp : ∀ v, ports G v ≤ D)
    (a : ℕ) (ha : a+22 ≤ Nat.clog 2 (Fintype.card V))
    (L : Lists G (Nat.clog 2 D)) (label : V ↪ Word (Nat.clog 2 (Fintype.card V))) :
    let n := Fintype.card V
    RawSlots hr a D (fun d => logPrice n * Real.sqrt (2*(D:ℝ)) * Real.sqrt ((n:ℝ)*d))
      L.ports label (.neighbors label _) (L.raw label) :=
  ((guarded_list hG hr hne D hd hD hp a ha).physical hne hd hD hp ha).use label
    (Adapter.neighbors_supplies label L)
    (request_width (Nat.le_pow_clog (by decide) _) (Nat.clog_mono_right 2 hD))

theorem raw_matrix (hG : G.IsAcyclic) (hr : G.Reachable s t) (hne : s ≠ t)
    (a : ℕ) (ha : a+22 ≤ Nat.clog 2 (Fintype.card V))
    (id : V ↪ Fin (2^Nat.clog 2 (Fintype.card V))) :
    let n := Fintype.card V
    RawSlots hr a n (fun d => logPrice n * Real.sqrt 2 * n * Real.sqrt d)
      (matrix G id) (id.trans (digits _)) (.bit id s) (matrixRaw G) :=
  ((guarded_matrix hG hr hne a ha).physical hne (Fintype.card_pos_iff.mpr ⟨s⟩)
    le_rfl (ports_le G) ha).use _ (Adapter.bit_supplies G id s)
      (matrix_width (Nat.le_pow_clog (by decide) _))

end PathPrinting.Forest
