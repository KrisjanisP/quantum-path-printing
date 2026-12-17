module

public import PathPrinting.BitCommon
public import PathPrinting.BitBudget

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

variable {V : Type} [Fintype V] {G : SimpleGraph V} {s t : V} {a D : ℕ}

/-- Joint charge for a specified set of operations inside each instruction.
The multiplier `R` is the maximum overhead per unit of power debit. -/
def RunPrice (hr : G.Reachable s t) (D : ℕ)
    (P : ClockProgram (Classical.choice hr) a (fun _ => slotCapacity D))
    (price : ℕ → ℝ) (R K : ℕ) (law : Paid (((Option Bool × List V) × ℕ) × ℕ)) :=
  let n := Fintype.card V
  let M := 2*D*n
  let t₀ := price (G.dist s t)
  law.send Prod.fst = scaleRun P.machine K M ∧
    (∀ z ∈ law.support,
      z.2 ≤ powerCutoff n K M ∧ z.1.2 ≤ R*z.2 ∧ z.1.1.2 ≤ 5*z.2+startup n a ∧
        z.1.1.1.2.length ≤ z.1.1.2) ∧
    (G.dist s t ≤ K →
      law.Meets (fun y =>
        Flat.OnTime (Printed G s t) t₀ (startup n a) y.1 ∧ (y.2:ℝ) ≤ R*t₀)
        t₀ (1/(n:ℝ)^a))

def ArithmeticPrice (hr : G.Reachable s t) (D : ℕ)
    (P : ClockProgram (Classical.choice hr) a (fun _ => slotCapacity D))
    (A : P.Engines) (price : ℕ → ℝ) :=
  let n := Fintype.card V
  let M := 2*D*n
  ∀ K, K ≤ n →
    Flat.Safe P.machine.next (limit n a K M) (scaleLoad P.machine K M) (powerCutoff n K M) ∧
    RunPrice hr D P price (bitRate (Nat.clog 2 n)) K (P.bitRun A K M)

theorem ClockProgram.meter_price {hr : G.Reachable s t}
    {P : ClockProgram (Classical.choice hr) a (fun _ => slotCapacity D)}
    {f : Store V a → ℕ} {R : ℕ} (h : ∀ x, f x ≤ R * Flat.debit (P.machine.next x))
    (hD : D ≤ Fintype.card V)
    (hc : ScaleCompiled P.machine hr (fun _ => slotCapacity D))
    {price : ℕ → ℝ} (hp : ScalePrice P.machine G s t D price) :
    let n := Fintype.card V
    let M := 2*D*n
    ∀ K, K ≤ n →
      Flat.Safe P.machine.next (limit n a K M) (scaleLoad P.machine K M) (powerCutoff n K M) ∧
      RunPrice hr D P price R K (P.meter f K M) := by
  intro n M K hk
  have hm : M ≤ 2*n^2 := by
    unfold M
    rw [sq,← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hD)
  exact ⟨(hc.law hk hm).1,P.meter_send f K M,meter_bound h hc hk hm,
    fun hd => (Flat.assess_meets h).mpr (hp K hd hk).2.1⟩

theorem ClockProgram.Priced.price {hr : G.Reachable s t}
    {P : ClockProgram (Classical.choice hr) a (fun _ => slotCapacity D)}
    {A : P.Engines} (h : P.Priced A) (hD : D ≤ Fintype.card V)
    (hc : ScaleCompiled P.machine hr (fun _ => slotCapacity D))
    {price : ℕ → ℝ} (hp : ScalePrice P.machine G s t D price) :
    ArithmeticPrice hr D P A price :=
  meter_price h.fee_le hD hc hp

/-- One addressed machine, common register widths and fixed arithmetic
programs at every address, chosen before any distance cap. -/
def ArithmeticSlots (hr : G.Reachable s t) (a D : ℕ) (price : ℕ → ℝ) :=
  let n := Fintype.card V
  let c := fun _ : V => slotCapacity D
  let u := Nat.clog 2 n
  ∃ (P : ClockProgram (Classical.choice hr) a c) (E : P.Codes (92*u)) (A : P.Engines),
    (∃ r : Dispatch V a, r.Realizes hr c ∧ P.machine = r.withScale P.key) ∧
    ScaleCompiled P.machine hr c ∧ P.Priced A ∧
    (∀ x, (P.code x).Limited (2*D*n) ∧
      (P.code x).SharedTape u (92*u) (A x) (E x)) ∧
    ArithmeticPrice hr D P A price

theorem QuantumSlots.arithmetic {hr : G.Reachable s t} {price : ℕ → ℝ}
    (h : QuantumSlots hr a D price) (hD : D ≤ Fintype.card V)
    (ha : a+22 ≤ Nat.clog 2 (Fintype.card V)) :
    ArithmeticSlots hr a D price := by
  obtain ⟨P,E,hr',hc,hl,hp⟩ := h
  obtain ⟨A,hA⟩ := P.priced ha
  exact ⟨P,E,A,hr',hc,hA,fun x => ⟨(hl x).1,hA.shared E x⟩,hA.price hD hc hp⟩

theorem arithmetic_slots (hG : G.IsAcyclic) (hr : G.Reachable s t) (hne : s ≠ t)
    (D : ℕ) (hd : 0 < D) (hD : D ≤ Fintype.card V) (hp : ∀ v, ports G v ≤ D)
    (a : ℕ) (ha : a+22 ≤ Nat.clog 2 (Fintype.card V)) :
    ArithmeticSlots hr a D (slotPrice (Fintype.card V) D) :=
  (quantum_slots hG hr hne D hd hD hp a ha).arithmetic hD ha

theorem arithmetic_list (hG : G.IsAcyclic) (hr : G.Reachable s t) (hne : s ≠ t)
    (D : ℕ) (hd : 0 < D) (hD : D ≤ Fintype.card V) (hp : ∀ v, ports G v ≤ D)
    (a : ℕ) (ha : a+22 ≤ Nat.clog 2 (Fintype.card V)) :
    let n := Fintype.card V
    ArithmeticSlots hr a D (fun d => logPrice n * Real.sqrt (2*(D:ℝ)) * Real.sqrt ((n:ℝ)*d)) :=
  (quantum_list hG hr hne D hd hD hp a ha).arithmetic hD ha

theorem arithmetic_matrix (hG : G.IsAcyclic) (hr : G.Reachable s t) (hne : s ≠ t)
    (a : ℕ) (ha : a+22 ≤ Nat.clog 2 (Fintype.card V)) :
    let n := Fintype.card V
    ArithmeticSlots hr a n (fun d => logPrice n * Real.sqrt 2 * n * Real.sqrt d) :=
  (quantum_matrix hG hr hne a ha).arithmetic le_rfl ha

end PathPrinting.Forest
