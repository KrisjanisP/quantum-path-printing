module

public import PathPrinting.ArborPublic
public import PathPrinting.ArborWork
public import PathPrinting.ArborNumbering

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor
open Physical
open scoped Classical

set_option synthInstance.maxSize 1024
variable {n a D r l : ℕ} {s t : Fin n} {ha : a+22 ≤ digits n}
  {G : SimpleGraph (Fin n)} {A : Type} [Fintype A] [DecidableEq A]

/-- Replace the whole setup, including the decoder correctness field.
The instruction alphabet depends on that setup, hence `HEq`. -/
theorem numeric_turn (C : Console s t ha D) (fallback) (x : StreamState (Fin n) a)
    (m : Balance (Fin n)) :
    HEq (Dialogue.Instruction.unroll C.step fallback (codes (Fin n) a) (C.enter x m))
      (countSchedule (numberedSetup s t (Line.positive ha)) (seats n D) a x m.val) := by
  rw [C.counted,numberedSetup_eq]

/-- The hardware and control choices made before specifying a graph.
`step` is a finite function. The price of computing it is separate. -/
structure Rig (s t : Fin n) (ha : a+22 ≤ digits n) (D : ℕ) where
  console : Console s t ha D
  engine : Engines
  counts : ∀ fallback x m,
    HEq (Dialogue.Instruction.unroll console.step fallback (codes (Fin n) a) (console.enter x m))
      (countSchedule (numberedSetup s t (Line.positive ha)) (seats n D) a x m.val)
  trace : ∀ i : Index s t ha D, (job i).Arithmetic engine
  initial : Nonempty (Dirty s t ha D)

theorem rig (s t : Fin n) (ha : a+22 ≤ digits n) (D : ℕ) :
    Nonempty (Rig s t ha D) := by
  obtain ⟨C⟩ := station (numbered s t (Line.positive ha)) (seats n D) ha
  obtain ⟨e,he⟩ := arithmetic s t ha D
  exact ⟨⟨C,e,numeric_turn (ha := ha) C,he,dirty s t ha D⟩⟩

theorem mass_room (hD : D ≤ population n) : 2*D*population n ≤ 2*(population n)^2 := by
  rw [sq,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hD)

/-- Both the component-volume and the access-specific inequalities concern
the instrumented station itself. The archive is an encoding bound at the
interface and includes the arithmetic deck and its counters. -/
structure Runs (R : Rig s t ha D) (hr : G.Reachable s t) (hne : s ≠ t)
    (hD : D ≤ population n) (price : ℕ → ℝ) (δ : ℝ)
    (B : Adapter (Fin n) A (Nat.clog 2 D) r l) (O : A → Word r) : Prop where
  base : Works hr hne ha D price δ B O
  space : ∀ m K M, K ≤ population n → M ≤ 2*(population n)^2 →
    Fintype.card (Archive hne R.console B O m K M) ≤
      2^((activeWidth a+880)*digits n + r*(l+1))
  volume : ∀ (m : Scratch (digits n)) (d : Dirty s t ha D) (h : Powered s t ha B O m hne)
      K (hk : K ≤ population n) M (hm : M ≤ 2*(population n)^2),
    let W := Terminal.volume G s (seats n D)
    W ≤ M → Billed hr ha D l K M
      (fun j => powerRate (population n) * Real.sqrt ((j:ℝ)*W))
      (logPrice (population n) * Real.sqrt ((K:ℝ)*M)) δ
      (receipt R.console R.engine d B O m hne h hk hm)
  fixed : ∀ (m : Scratch (digits n)) (d : Dirty s t ha D) (h : Powered s t ha B O m hne)
      K (hk : K ≤ population n),
    Billed hr ha D l K (2*D*population n) price (price K) δ
      (receipt R.console R.engine d B O m hne h hk (mass_room hD))

theorem Works.runs (R : Rig s t ha D) {hr : G.Reachable s t} {hne : s ≠ t}
    (hD : D ≤ population n) {price : ℕ → ℝ} {δ : ℝ}
    (B : Adapter (Fin n) A (Nat.clog 2 D) r l) (hA : Fintype.card A ≤ 2^(2*digits n))
    {O : A → Word r} (v : Works hr hne ha D price δ B O) :
    Runs R hr hne hD price δ B O := by
  refine ⟨v,fun m _ _ => archive_card hne R.console B O m hD hA,?_,?_⟩
  · intro m d h K hk M hm W hw
    exact (((v.2.2 m).2 K hk).1 M hm).2.2 hw h |>.bill R.console R.engine d hk hm
  · intro m d h K hk
    exact (((v.2.2 m).2 K hk).2 h).bill R.console R.engine d hk (mass_room hD)

end PathPrinting.Forest.Arbor
