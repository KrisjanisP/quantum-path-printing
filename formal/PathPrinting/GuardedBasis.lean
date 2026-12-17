module

public import PathPrinting.QubitReadout
public import PathPrinting.ClockBasis
public import PathPrinting.GuardedSlots

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

variable {V S X : Type} [Fintype V] {G : SimpleGraph V} {s t : V} {p : G.Walk s t}
  {a w d D : ℕ} {c : V → ℕ} {T : Option ℕ} {μ : PMF X}

theorem ClockReading.qubits (z : ClockReading p (a+5) c T X μ w)
    (ht : T.getD 0 ≤ 8*Fintype.card V) (ha : a+22 ≤ Nat.clog 2 (Fintype.card V))
    (hc : ∑ v, c v ≤ 2*(Fintype.card V)^2) :
    z.readout.OnQubits z.clock (92*Nat.clog 2 (Fintype.card V)) μ w :=
  (z.basis ht ha hc).2.qubits

namespace ClockCommand

def Encoding (d : ℕ) : ClockCommand p a c T S → Type
  | .read z _ => z.readout.Basis z.clock ↪ (Fin d → Bool)
  | _ => Unit

def Implements (d : ℕ) : (q : ClockCommand p a c T S) → q.Encoding d → Prop
  | .read (μ := μ) (w := w) z _, e =>
    let L := z.readout
    Measures (L.unitary z.clock e) (L.ket z.clock e)
      (padRead e (L.read z.clock) L.null) μ ∧ w = 2^(Slots.precisionStages z.clock L.prec)-1
  | _, _ => True

theorem Measured.implements {q : ClockCommand p a c T S} (h : q.Measured d) :
    ∃ e : q.Encoding d, q.Implements d e := by
  cases q with
  | read z => exact WalkReadout.OnBits.qubits h
  | _ => exact ⟨(),trivial⟩

end ClockCommand

def ClockProgram.Codes (P : ClockProgram p a c) (d : ℕ) := ∀ b, (P.code b).Encoding d

theorem ClockProgram.qubits (P : ClockProgram p a c)
    (ha : a+22 ≤ Nat.clog 2 (Fintype.card V)) (hc : ∑ v, c v ≤ 2*(Fintype.card V)^2) :
    let d := 92*Nat.clog 2 (Fintype.card V)
    ∃ E : P.Codes d, ∀ b, (P.code b).Implements d (E b) := by
  choose E hE using fun b => (P.measured ha hc b).implements
  exact ⟨E,hE⟩

/-- One bit-table and one choice of measurement encodings, before
loading any cap. The same number of qubits suffices at every reading.
This counts register dimension, not synthesis or transient gate scratch. -/
def QuantumSlots (hr : G.Reachable s t) (a D : ℕ) (price : ℕ → ℝ) :=
  let n := Fintype.card V
  let c := fun _ : V => slotCapacity D
  let d := 92*Nat.clog 2 n
  ∃ (P : ClockProgram (Classical.choice hr) a c) (E : P.Codes d),
    (∃ r : Dispatch V a, r.Realizes hr c ∧ P.machine = r.withScale P.key) ∧
    ScaleCompiled P.machine hr c ∧
    (∀ b, (P.code b).Limited (2*D*n) ∧ (P.code b).Implements d (E b)) ∧
    ScalePrice P.machine G s t D price

theorem GuardedSlots.qubits {hr : G.Reachable s t} {price : ℕ → ℝ}
    (h : GuardedSlots hr a D price) (hd : 0 < D) (hD : D ≤ Fintype.card V)
    (ha : a+22 ≤ Nat.clog 2 (Fintype.card V)) : QuantumSlots hr a D price := by
  obtain ⟨P,hr',hR,hl,hp⟩ := h
  have hc : (∑ _ : V, slotCapacity D) ≤ 2*(Fintype.card V)^2 := by
    apply (slot_total V (hd.trans_le hD) hd).2.trans
    rw [sq,← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hD)
  obtain ⟨E,hE⟩ := P.qubits ha hc
  exact ⟨P,E,hr',hR,fun b => ⟨hl b,hE b⟩,hp⟩

theorem quantum_slots (hG : G.IsAcyclic) (hr : G.Reachable s t) (hne : s ≠ t)
    (D : ℕ) (hd : 0 < D) (hD : D ≤ Fintype.card V) (hp : ∀ v, ports G v ≤ D)
    (a : ℕ) (ha : a+22 ≤ Nat.clog 2 (Fintype.card V)) :
    QuantumSlots hr a D (slotPrice (Fintype.card V) D) :=
  (guarded_slots hG hr hne D hd hD hp a ha).qubits hd hD ha

theorem quantum_list (hG : G.IsAcyclic) (hr : G.Reachable s t) (hne : s ≠ t)
    (D : ℕ) (hd : 0 < D) (hD : D ≤ Fintype.card V) (hp : ∀ v, ports G v ≤ D)
    (a : ℕ) (ha : a+22 ≤ Nat.clog 2 (Fintype.card V)) :
    let n := Fintype.card V
    QuantumSlots hr a D (fun d => logPrice n * Real.sqrt (2*(D:ℝ)) * Real.sqrt ((n:ℝ)*d)) :=
  (guarded_list hG hr hne D hd hD hp a ha).qubits hd hD ha

theorem quantum_matrix (hG : G.IsAcyclic) (hr : G.Reachable s t) (hne : s ≠ t)
    (a : ℕ) (ha : a+22 ≤ Nat.clog 2 (Fintype.card V)) :
    let n := Fintype.card V
    QuantumSlots hr a n (fun d => logPrice n * Real.sqrt 2 * n * Real.sqrt d) :=
  (guarded_matrix hG hr hne a ha).qubits (Fintype.card_pos_iff.mpr ⟨s⟩) le_rfl ha

end PathPrinting.Forest
