module

public import PathPrinting.ArborMeter

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor
open Physical
open Selector (Pinout)
open scoped Classical

set_option synthInstance.maxSize 1024
variable {n a D r l : ℕ} {s t : Fin n} {ha : a+22 ≤ digits n}
  {G : SimpleGraph (Fin n)} {A : Type} [Fintype A] [DecidableEq A]
  {B : Adapter (Fin n) A (Nat.clog 2 D) r l} {O : A → Word r}
  {R : Rig s t ha D} {hr : G.Reachable s t} {hne : s ≠ t} {hD : D ≤ population n}
  {price : ℕ → ℝ} {δ : ℝ}

/-- In addition to the logical archive allow the full address, candidate,
fallback, suffix, comparator, and swap workspace simultaneously. -/
abbrev Loom (hne : s ≠ t) (C : Console s t ha D)
    (B : Adapter (Fin n) A (Nat.clog 2 D) r l) (O : A → Word r) (m : Scratch (digits n))
    (K M : ℕ) :=
  Archive hne C B O m K M × Selector.Input (digits n) (Nat.clog 2 D) ×
    Selector.Label (digits n) (Nat.clog 2 D)

theorem Runs.loom (v : Runs R hr hne hD price δ B O)
    (m : Scratch (digits n)) {K M : ℕ} (hk : K ≤ population n) (hm : M ≤ 2*(population n)^2) :
    Fintype.card (Loom hne R.console B O m K M) ≤
      2^((activeWidth a+891)*digits n + r*(l+1)) := by
  have hp : Nat.clog 2 D ≤ digits n := Nat.clog_mono_right 2 hD
  unfold Loom
  rw [Fintype.card_prod,Fintype.card_prod (α := Selector.Input (digits n) (Nat.clog 2 D)),
    Selector.card_input,Selector.card_label]
  apply (Nat.mul_le_mul_right _ (v.space m K M hk hm)).trans
  rw [← pow_add,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  simp only [Nat.add_mul]
  omega

/-- The oracle may use any values off the embedded addresses. Execution
only needs `P`, the full word function, and the normalization proof. -/
structure Connected (R : Rig s t ha D) (hr : G.Reachable s t) (hne : s ≠ t)
    (hD : D ≤ population n) (price : ℕ → ℝ) (δ : ℝ)
    (P : Pinout (digits n) B) (O : A → Word r) : Prop where
  base : Runs R hr hne hD price δ B O
  space : ∀ m K M, K ≤ population n → M ≤ 2*(population n)^2 →
    Fintype.card (Loom hne R.console B O m K M) ≤
      2^((activeWidth a+891)*digits n + r*(l+1))
  gates : extraGates n D ≤ 52*digits n+10
  exists_raw : ∃ W : Word (digits n+Nat.clog 2 D) → Word r, ∀ x, W (P.address x) = O x
  normal : ∀ W : Word (digits n+Nat.clog 2 D) → Word r,
    (∀ x, W (P.address x) = O x) → ∀ m, Energized P W m hne ha
  volume : ∀ W : Word (digits n+Nat.clog 2 D) → Word r, (∀ x, W (P.address x) = O x) →
    ∀ m (d : Dirty s t ha D) (g : Energized P W m hne ha)
      K (hk : K ≤ population n) M (hm : M ≤ 2*(population n)^2),
    let V := Terminal.volume G s (seats n D)
    V ≤ M → Routed hr ha D l K M
      (fun j => powerRate (population n) * Real.sqrt ((j:ℝ)*V))
      (logPrice (population n) * Real.sqrt ((K:ℝ)*M)) δ (wired R d P W m hne g hk hm)
  fixed : ∀ W : Word (digits n+Nat.clog 2 D) → Word r, (∀ x, W (P.address x) = O x) →
    ∀ m (d : Dirty s t ha D) (g : Energized P W m hne ha) K (hk : K ≤ population n),
    Routed hr ha D l K (2*D*population n) price (price K) δ
      (wired R d P W m hne g hk (mass_room hD))

theorem Runs.connect (v : Runs R hr hne hD price δ B O) (P : Pinout (digits n) B) :
    Connected R hr hne hD price δ P O := by
  refine ⟨v,fun m _ _ => v.loom m,extraGates_le hD,P.extension O,
    fun W hw m => energized P W m hne O hw (v.base.2.2 m).1,?_,?_⟩
  · intro W hw m d g K hk M hm V hv
    have h := (v.base.2.2 m).1
    rw [wired_eq R d P W m hne O hw h g hk hm]
    exact (v.volume m d h K hk M hm hv).route
  · intro W hw m d g K hk
    have h := (v.base.2.2 m).1
    rw [wired_eq R d P W m hne O hw h g hk (mass_room hD)]
    exact (v.fixed m d h K hk).route

end PathPrinting.Forest.Arbor
