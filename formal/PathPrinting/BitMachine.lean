module

public import PathPrinting.BitExecute
public import PathPrinting.BitModel

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

variable {V : Type} [Fintype V] {G : SimpleGraph V} {s t : V} {a D : ℕ}

/-- In `execute` the measurement laws are computed from amplitudes and each
successor receives the scratch returned by the last instruction. -/
def ExecutedSlots (hr : G.Reachable s t) (a D : ℕ) (price : ℕ → ℝ) :=
  let n := Fintype.card V
  let u := Nat.clog 2 n
  let M := 2*D*n
  let c := fun _ : V => slotCapacity D
  ∃ (P : ClockProgram (Classical.choice hr) a c) (E : P.Codes (92*u)) (A : P.Engines)
      (h : P.Priced A),
    (∃ r : Dispatch V a, r.Realizes hr c ∧ P.machine = r.withScale P.key) ∧
    ScaleCompiled P.machine hr c ∧
    (∀ x, (P.code x).Limited M ∧ (P.code x).SharedTape u (92*u) (A x) (E x)) ∧
    Fintype.card (Work V a) = 2^((dispatchWidth a+938)*u) ∧
    ∀ (m : Scratch u) (K : ℕ), K ≤ n →
      Flat.Safe (h.next E) (limit n a K M) (scaleLoad P.machine K M,m) (powerCutoff n K M) ∧
      RunPrice hr D P price (bitRate u) K (h.execute E m K M)

theorem ArithmeticSlots.execute {hr : G.Reachable s t} {price : ℕ → ℝ}
    (h : ArithmeticSlots hr a D price) : ExecutedSlots hr a D price := by
  obtain ⟨P,E,A,hr',hc,hA,hl,hp⟩ := h
  refine ⟨P,E,A,hA,hr',hc,hl,work_card V a,?_⟩
  intro m K hk
  rw [hA.safe_iff,hA.execute_eq]
  exact hp K hk

theorem executed_slots (hG : G.IsAcyclic) (hr : G.Reachable s t) (hne : s ≠ t)
    (D : ℕ) (hd : 0 < D) (hD : D ≤ Fintype.card V) (hp : ∀ v, ports G v ≤ D)
    (a : ℕ) (ha : a+22 ≤ Nat.clog 2 (Fintype.card V)) :
    ExecutedSlots hr a D (slotPrice (Fintype.card V) D) :=
  (arithmetic_slots hG hr hne D hd hD hp a ha).execute

theorem executed_list (hG : G.IsAcyclic) (hr : G.Reachable s t) (hne : s ≠ t)
    (D : ℕ) (hd : 0 < D) (hD : D ≤ Fintype.card V) (hp : ∀ v, ports G v ≤ D)
    (a : ℕ) (ha : a+22 ≤ Nat.clog 2 (Fintype.card V)) :
    let n := Fintype.card V
    ExecutedSlots hr a D (fun d => logPrice n * Real.sqrt (2*(D:ℝ)) * Real.sqrt ((n:ℝ)*d)) :=
  (arithmetic_list hG hr hne D hd hD hp a ha).execute

theorem executed_matrix (hG : G.IsAcyclic) (hr : G.Reachable s t) (hne : s ≠ t)
    (a : ℕ) (ha : a+22 ≤ Nat.clog 2 (Fintype.card V)) :
    let n := Fintype.card V
    ExecutedSlots hr a n (fun d => logPrice n * Real.sqrt 2 * n * Real.sqrt d) :=
  (arithmetic_matrix hG hr hne a ha).execute

end PathPrinting.Forest
