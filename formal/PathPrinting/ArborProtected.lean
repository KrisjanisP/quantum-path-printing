module

public import PathPrinting.ArborRelayed
public import PathPrinting.ArborScreenSpace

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
  {P : Selector.Pinout (digits n) B} {C : Chip (naming n) B T Z}
  {price : ℕ → ℝ} {δ : ℝ}

theorem gain_le (ha : a+22 ≤ digits n) (hD : D ≤ population n) (l : ℕ) :
    gain n a D l ≤ (40*(l+1)+420)*digits n + 240*(a+22)*(digits n)^3 := by
  have hs := spread_le ha hD l
  unfold spread Chip.factor at hs
  rw [gain,Ingress.factor,Nat.add_mul]
  nlinarith only [hs]

theorem Line.cells_le {X : Type} (J : Line n a X) (hD : D ≤ population n)
    (hn : 0 < n) (ha : a+22 ≤ digits n) (h : J.Ready) :
    Ingress.cells (J.decode D hn ha h).panel ≤ 27*digits n :=
  (Ingress.cells_le _).trans (J.span_le hD ha h _)

/-- In the new execution every raw query is driven by the prepared packet.
The multiplier counts script entries relative to the routed reader. -/
structure Protected (R : Rig s t ha D) (hr : G.Reachable s t) (hne : s ≠ t)
    (hD : D ≤ population n) (price : ℕ → ℝ) (δ : ℝ)
    (L : Ingress.Leads P C) (O : A → Word r) : Prop where
  base : FittedRig R hr hne hD price δ P C O
  space : ∀ m K M, K ≤ population n → M ≤ 2*(population n)^2 → ∀ q ≤ 27*digits n,
    Fintype.card (Workshop Z q hne R.console B O m K M) ≤
      2^((activeWidth a+1100+2*a+4*l)*digits n + r*(l+1))
  expansion : gain n a D l ≤ (40*(l+1)+420)*digits n + 240*(a+22)*(digits n)^3
  normal : ∀ W : Word (digits n+Nat.clog 2 D) → Word r,
    (∀ x, W (P.address x) = O x) → ∀ m, Feed.Normal (screened L W m hne ha)
  volume : ∀ W : Word (digits n+Nat.clog 2 D) → Word r, (∀ x, W (P.address x) = O x) →
    ∀ m (d : Dirty s t ha D) (g : Feed.Normal (screened L W m hne ha))
      K (hk : K ≤ population n) M (hm : M ≤ 2*(population n)^2),
    let V := Terminal.volume G s (seats n D)
    V ≤ M → Detailed hr ha D l K M
      (fun j => powerRate (population n) * Real.sqrt ((j:ℝ)*V))
      (logPrice (population n) * Real.sqrt ((K:ℝ)*M)) δ
      (Feed.play hne R d (screened L W m hne ha) g hk hm) (gain n a D l)
  fixed : ∀ W : Word (digits n+Nat.clog 2 D) → Word r, (∀ x, W (P.address x) = O x) →
    ∀ m (d : Dirty s t ha D) (g : Feed.Normal (screened L W m hne ha)) K (hk : K ≤ population n),
    Detailed hr ha D l K (2*D*population n) price (price K) δ
      (Feed.play hne R d (screened L W m hne ha) g hk (mass_room hD)) (gain n a D l)

theorem FittedRig.protect (v : FittedRig R hr hne hD price δ P C O) (L : Ingress.Leads P C) :
    Protected R hr hne hD price δ L O := by
  refine ⟨v,fun m _ _ hk hm _ hq => v.base.workshop v.chip m hk hm hq,gain_le ha hD l,
    fun W hw m => (screened_sim L W m hne v.chip hD ha).normal (v.base.normal W hw m),?_,?_⟩
  · intro W hw m d g K hk M hm V hv
    have h := v.base.normal W hw m
    exact (v.base.volume W hw m d h K hk M hm hv).detail_at (gain_pos n a D l)
      (screened_coupled L W m hne v.chip hD R d h g hk hm)
  · intro W hw m d g K hk
    have h := v.base.normal W hw m
    exact (v.base.fixed W hw m d h K hk).detail_at (gain_pos n a D l)
      (screened_coupled L W m hne v.chip hD R d h g hk (mass_room hD))

end PathPrinting.Forest.Arbor
