module

public import PathPrinting.WireExecute

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

variable {V : Type} [Fintype V] {G : SimpleGraph V} {s t : V} {a D : ℕ}

/-- Every read starts on the specified pin state. The original invoice
pays for doubly controlled walks. The separate overhead covers the
arithmetic writes and controlled comparison, flag and Hadamard gates. -/
def WiredSlots (hr : G.Reachable s t) (a D : ℕ) (price : ℕ → ℝ) :=
  let n := Fintype.card V
  let u := Nat.clog 2 n
  let M := 2*D*n
  let c := fun _ : V => slotCapacity D
  ∃ (P : ClockProgram (Classical.choice hr) a c) (A : P.Engines) (h : P.Priced A),
    (∃ r : Dispatch V a, r.Realizes hr c ∧ P.machine = r.withScale P.key) ∧
    ScaleCompiled P.machine hr c ∧
    (∀ x, (P.code x).Limited M ∧ (P.code x).Wired u (A x)) ∧
    Fintype.card (Work V a) = 2^((dispatchWidth a+938)*u) ∧
    ∀ (m : Scratch u) (K : ℕ), K ≤ n →
      Flat.Safe h.wireStep (limit n a K M) (scaleLoad P.machine K M,m) (powerCutoff n K M) ∧
      RunPrice hr D P price (wireRate u) K (h.wireRun m K M)

theorem GuardedSlots.wired {hr : G.Reachable s t} {price : ℕ → ℝ}
    (h : GuardedSlots hr a D price) (hd : 0 < D) (hD : D ≤ Fintype.card V)
    (ha : a+22 ≤ Nat.clog 2 (Fintype.card V)) : WiredSlots hr a D price := by
  obtain ⟨P,hr',hc,hl,hp⟩ := h
  obtain ⟨A,hA⟩ := P.priced ha
  have hw : ∑ _ : V, slotCapacity D ≤ 2*(Fintype.card V)^2 := by
    apply (slot_total V (hd.trans_le hD) hd).2.trans
    rw [sq,← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hD)
  have he := hA.wire_space ha hw
  refine ⟨P,A,hA,hr',hc,fun x => ⟨hl x,(he x).1⟩,work_card V a,?_⟩
  intro m K hk
  rw [hA.wire_threads.safe_iff,hA.wireRun_eq]
  exact ClockProgram.meter_price (fun x => (he x).2) hD hc hp K hk

theorem wired_slots (hG : G.IsAcyclic) (hr : G.Reachable s t) (hne : s ≠ t)
    (D : ℕ) (hd : 0 < D) (hD : D ≤ Fintype.card V) (hp : ∀ v, ports G v ≤ D)
    (a : ℕ) (ha : a+22 ≤ Nat.clog 2 (Fintype.card V)) :
    WiredSlots hr a D (slotPrice (Fintype.card V) D) :=
  (guarded_slots hG hr hne D hd hD hp a ha).wired hd hD ha

theorem wired_list (hG : G.IsAcyclic) (hr : G.Reachable s t) (hne : s ≠ t)
    (D : ℕ) (hd : 0 < D) (hD : D ≤ Fintype.card V) (hp : ∀ v, ports G v ≤ D)
    (a : ℕ) (ha : a+22 ≤ Nat.clog 2 (Fintype.card V)) :
    let n := Fintype.card V
    WiredSlots hr a D (fun d => logPrice n * Real.sqrt (2*(D:ℝ)) * Real.sqrt ((n:ℝ)*d)) :=
  (guarded_list hG hr hne D hd hD hp a ha).wired hd hD ha

theorem wired_matrix (hG : G.IsAcyclic) (hr : G.Reachable s t) (hne : s ≠ t)
    (a : ℕ) (ha : a+22 ≤ Nat.clog 2 (Fintype.card V)) :
    let n := Fintype.card V
    WiredSlots hr a n (fun d => logPrice n * Real.sqrt 2 * n * Real.sqrt d) :=
  (guarded_matrix hG hr hne a ha).wired (Fintype.card_pos_iff.mpr ⟨s⟩) le_rfl ha

end PathPrinting.Forest
