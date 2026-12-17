module

public import PathPrinting.ArborMetered
public import PathPrinting.ArborPrintedWave
public import PathPrinting.ArborReadSpace

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor
open Physical
open scoped Classical

set_option synthInstance.maxSize 2048
variable {n a D r l j : ℕ} {s t : Fin n} {ha : a+22 ≤ digits n}
  {G : SimpleGraph (Fin n)} {A T Z : Type} [Fintype A] [DecidableEq A] [Fintype Z]
  {B : Adapter (Fin n) A (Nat.clog 2 D) r l} {O : A → Word r}
  {R : Rig s t ha D} {hr : G.Reachable s t} {hne : s ≠ t} {hD : D ≤ population n}
  {P : Selector.Pinout (digits n) B} {C : Chip (naming n) B T Z}
  {L : Ingress.Leads P C} {price : ℕ → ℝ} {δ : ℝ}

/-- A reusable interface for replacing the reader. Both pricing conventions
observe the same station and feed. `j` applies to local script entries only. -/
structure Feed.Service (R : Rig s t ha D) (hr : G.Reachable s t) (hne : s ≠ t)
    (hD : D ≤ population n) (price : ℕ → ℝ) (δ : ℝ) (l j : ℕ) (f : Feed s t ha D) : Prop where
  normal : Normal f
  volume : ∀ (d : Dirty s t ha D) (g : Normal f) K (hk : K ≤ population n)
    M (hm : M ≤ 2*(population n)^2),
    let V := Terminal.volume G s (seats n D)
    V ≤ M → Metered hr ha D l K M j
      (fun i => powerRate (population n) * Real.sqrt ((i:ℝ)*V))
      (logPrice (population n) * Real.sqrt ((K:ℝ)*M)) δ (meter hne R d f g hk hm)
  fixed : ∀ (d : Dirty s t ha D) (g : Normal f) K (hk : K ≤ population n),
    Metered hr ha D l K (2*D*population n) j price (price K) δ
      (meter hne R d f g hk (mass_room hD))

theorem Connected.service (v : Connected R hr hne hD price δ P O)
    {W : Word (digits n+Nat.clog 2 D) → Word r} (hw : ∀ x, W (P.address x) = O x)
    {m : Scratch (digits n)} {f : Feed s t ha D} (hj : 1 ≤ j) (hf : Feed.Normal f)
    (hc : ∀ (d : Dirty s t ha D) (h : Energized P W m hne ha) (g : Feed.Normal f)
      {K M : ℕ} (hk : K ≤ population n) (hm : M ≤ 2*(population n)^2),
      Coupled j (wired R d P W m hne h hk hm) (Feed.play hne R d f g hk hm)) :
    Feed.Service R hr hne hD price δ l j f := by
  have h := v.normal W hw m
  refine ⟨hf,?_,?_⟩
  · intro d g K hk M hm V hv
    exact ((v.volume W hw m d h K hk M hm hv).detail_at hj (hc d h g hk hm)).metered
  · intro d g K hk
    exact ((v.fixed W hw m d h K hk).detail_at hj (hc d h g hk (mass_room hD))).metered

/-- In the reflected replay the request supplies numbered fields.
No interpreted vertex predicate or pin-sign function is an input. -/
structure Reflected (R : Rig s t ha D) (hr : G.Reachable s t) (hne : s ≠ t)
    (hD : D ≤ population n) (price : ℕ → ℝ) (δ : ℝ)
    (L : Ingress.Leads P C) (O : A → Word r) : Prop where
  base : Protected R hr hne hD price δ L O
  space : ∀ m K M, K ≤ population n → M ≤ 2*(population n)^2 →
    ∀ q d b k, Nat.clog 2 D + q ≤ 27*digits n → d ≤ 27*digits n →
    b ≤ 33*digits n → k ≤ 32*digits n →
    Fintype.card (Theater Z q d b k hne R.console B O m K M) ≤
      2^((activeWidth a+1550+2*a+4*l)*digits n + 2*(r*(l+1)))
  expansion : turnFactor n a D r l ≤ (40*(l+1)+420)*digits n + 240*(a+22)*(digits n)^3 +
    (3200*(digits n)^2 + 8*(r*(l+1)))
  operates : ∀ W : Word (digits n+Nat.clog 2 D) → Word r, (∀ x, W (P.address x) = O x) →
    ∀ {X : Type} (J : Line n a X) (h : J.Ready), J.Operates L s O W ha h
  run : ∀ W : Word (digits n+Nat.clog 2 D) → Word r, (∀ x, W (P.address x) = O x) →
    ∀ m, Feed.Service R hr hne hD price δ l (turnFactor n a D r l) (reflected L W m hne ha)

theorem Protected.reflect (v : Protected R hr hne hD price δ L O) :
    Reflected R hr hne hD price δ L O := by
  refine ⟨v,fun m _ _ hk hm _ _ _ _ hp hd hb ht => v.theater m hk hm hp hd hb ht,
    turnFactor_le ha hD r l,fun W hw {_} J h => J.operates L s O W ha h v.base.chip hw,?_⟩
  intro W hw m
  have g := (reflected_sim L W m hne v.base.chip hD ha).normal (v.base.base.normal W hw m)
  exact v.base.base.service (m := m) hw (turnFactor_pos _ _ _ _ _) g
    (fun d h b {_ _} hk hm => reflected_coupled L W m hne v.base.chip hD R d h b hk hm)

end PathPrinting.Forest.Arbor
