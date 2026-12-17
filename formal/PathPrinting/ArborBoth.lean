module

public import PathPrinting.ArborCouple
public import PathPrinting.ArborSupply

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor
open Physical
open scoped Classical

set_option synthInstance.maxSize 2048
variable {n a D r l : ℕ} {s t : Fin n} {ha : a+22 ≤ digits n}
  {G : SimpleGraph (Fin n)} {A T Z : Type} [Fintype A] [DecidableEq A] [Fintype Z]
  {B : Adapter (Fin n) A (Nat.clog 2 D) r l} {O : A → Word r}
  {R : Rig s t ha D} {hr : G.Reachable s t} {hne : s ≠ t} {hD : D ≤ population n}
  {P : Selector.Pinout (digits n) B} {price : ℕ → ℝ} {δ : ℝ}

/-- In the assembled reader the query script includes the reversible
decoder, destination latch and exchange. Bus parsing and delivery still
use whole functions. The space bound includes the decoder workspace. -/
structure FittedRig (R : Rig s t ha D) (hr : G.Reachable s t) (hne : s ≠ t)
    (hD : D ≤ population n) (price : ℕ → ℝ) (δ : ℝ)
    (P : Selector.Pinout (digits n) B) (C : Chip (naming n) B T Z) (O : A → Word r) : Prop where
  base : Connected R hr hne hD price δ P O
  chip : C.Fits
  space : ∀ m K M, K ≤ population n → M ≤ 2*(population n)^2 →
    Fintype.card (Bench Z hne R.console B O m K M) ≤
      2^((activeWidth a+930+4*l)*digits n + r*(l+1))
  expansion : spread n D l ≤ 40*(l+1)*digits n
  normal : ∀ W : Word (digits n+Nat.clog 2 D) → Word r,
    (∀ x, W (P.address x) = O x) → ∀ m, Charged P C W m hne ha
  volume : ∀ W : Word (digits n+Nat.clog 2 D) → Word r, (∀ x, W (P.address x) = O x) →
    ∀ m (d : Dirty s t ha D) (g : Charged P C W m hne ha)
      K (hk : K ≤ population n) M (hm : M ≤ 2*(population n)^2),
    let V := Terminal.volume G s (seats n D)
    V ≤ M → Detailed hr ha D l K M
      (fun j => powerRate (population n) * Real.sqrt ((j:ℝ)*V))
      (logPrice (population n) * Real.sqrt ((K:ℝ)*M)) δ (assembled R d P C W m hne g hk hm)
  fixed : ∀ W : Word (digits n+Nat.clog 2 D) → Word r, (∀ x, W (P.address x) = O x) →
    ∀ m (d : Dirty s t ha D) (g : Charged P C W m hne ha) K (hk : K ≤ population n),
    Detailed hr ha D l K (2*D*population n) price (price K) δ
      (assembled R d P C W m hne g hk (mass_room hD))

theorem Connected.fit (v : Connected R hr hne hD price δ P O)
    {C : Chip (naming n) B T Z} (hc : C.Fits) : FittedRig R hr hne hD price δ P C O := by
  refine ⟨v,hc,fun m _ _ => v.bench hc m,spread_le ha hD l,
    fun W hw m => charged P C W m hne hc hD (v.normal W hw m),?_,?_⟩
  · intro W hw m d g K hk M hm V hv
    have h := v.normal W hw m
    exact (v.volume W hw m d h K hk M hm hv).detail
      (assembled_coupled R d P C W m hne hc hD h g hk hm)
  · intro W hw m d g K hk
    have h := v.normal W hw m
    exact (v.fixed W hw m d h K hk).detail
      (assembled_coupled R d P C W m hne hc hD h g hk (mass_room hD))

end PathPrinting.Forest.Arbor
