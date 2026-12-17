module

public import PathPrinting.PhysicalLaw

@[expose] public section
noncomputable section
namespace PathPrinting.Forest
open Physical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {s t : V} {a D : ℕ}

/-- On a fixed input graph, choose the controller and arithmetic once.
A labelling and port assignment then determine devices valid for every
adapter and raw representation supplying those ports. The target masks
and retention predicates are local operations in this model. -/
def PhysicalSlots (hr : G.Reachable s t) (a D : ℕ) (price : ℕ → ℝ) :=
  let n := Fintype.card V
  let u := Nat.clog 2 n
  let j := Nat.clog 2 D
  let c := fun _ : V => slotCapacity D
  ∃ (P : ClockProgram (Classical.choice hr) a c) (U : P.Engines) (hd : P.Priced U),
    (∃ r : Dispatch V a, r.Realizes hr c ∧ P.machine = r.withScale P.key) ∧
    ScaleCompiled P.machine hr c ∧
    (∀ x, (P.code x).Limited (2*D*n)) ∧
    Fintype.card (Work V a) = 2^((dispatchWidth a+938)*u) ∧
    ∀ (S : Ports G j) (label : V ↪ Word u),
      ∃ (E : P.Devices j) (h : P.Fitted S label E),
        ∀ {A : Type} [Fintype A] {r l : ℕ} {B : Adapter V A j r l} {O : A → Word r}
          (hb : B.Supplies O S), Fintype.card A ≤ 2^(2*u) → Metered price h hd hb

theorem GuardedSlots.physical {hr : G.Reachable s t} {price : ℕ → ℝ}
    (h : GuardedSlots hr a D price) (hne : s ≠ t)
    (hd : 0 < D) (hD : D ≤ Fintype.card V) (hp : ∀ v, ports G v ≤ D)
    (ha : a+22 ≤ Nat.clog 2 (Fintype.card V)) : PhysicalSlots hr a D price := by
  obtain ⟨P,hr',hc,hl,hs⟩ := h
  obtain ⟨U,hU⟩ := P.priced ha
  have hw : ∑ _ : V, slotCapacity D ≤ 2*(Fintype.card V)^2 := by
    apply (slot_total V (hd.trans_le hD) hd).2.trans
    rw [sq,← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hD)
  refine ⟨P,U,hU,hr',hc,hl,work_card V a,?_⟩
  intro S label
  obtain ⟨E,hE⟩ := P.fit S label hne hd hD hp ha
  exact ⟨E,hE,fun hb hA => hE.metered hU hb hA hD ha hc hw hs⟩

theorem physical_slots (hG : G.IsAcyclic) (hr : G.Reachable s t) (hne : s ≠ t)
    (D : ℕ) (hd : 0 < D) (hD : D ≤ Fintype.card V) (hp : ∀ v, ports G v ≤ D)
    (a : ℕ) (ha : a+22 ≤ Nat.clog 2 (Fintype.card V)) :
    PhysicalSlots hr a D (slotPrice (Fintype.card V) D) :=
  (guarded_slots hG hr hne D hd hD hp a ha).physical hne hd hD hp ha

end PathPrinting.Forest
