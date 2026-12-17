module

public import PathPrinting.ArborGateLine

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor
open Physical Physical.LocalBit

variable {n a D r l : ℕ} {s t : Fin n} {ha : a+22 ≤ digits n}
  {G : SimpleGraph (Fin n)} {hr : G.Reachable s t}
  {R : Rig s t ha D} {hne : s ≠ t} {hD : D ≤ population n}
  {price : ℕ → ℝ} {δ : ℝ} {A T Z M : Type}
  [Fintype A] [DecidableEq A] [Fintype Z] [DecidableEq M]
  {B : Adapter (Fin n) A (Nat.clog 2 D) r l} {O : A → Word r}
  {P : Selector.Pinout (digits n) B} {C : Chip (naming n) B T Z}
  {L : Ingress.Leads P C} (H : Harness L M)

/-- Replace the input, reflection and fetch scripts by their bit programs.
The multiplier applies to local entries; the raw calls have weight one.
The legacy service provides the common register bound via `base.base.space`. -/
structure Mounted (R : Rig s t ha D) (hr : G.Reachable s t) (hne : s ≠ t)
    (hD : D ≤ population n) (price : ℕ → ℝ) (δ : ℝ)
    (H : Harness L M) (O : A → Word r) : Prop where
  base : Zeroed R hr hne hD price δ L O
  operates : ∀ W : Word (digits n+Nat.clog 2 D) → Word r, (∀ x, W (P.address x) = O x) →
    ∀ {X : Type} (J : Line n a X) (h : J.Ready), J.BitOperates H O W ha s h
  run : ∀ W : Word (digits n+Nat.clog 2 D) → Word r, (∀ x, W (P.address x) = O x) →
    ∀ m, Feed.Restored R hr hne hD price δ l (5*turnFactor n a D r l) (bitFeed H W m hne ha) ∧
      ∀ {X : Type} (o : Order n a X) (h : o.Ready),
        o.wrapperOps M P s ha h ≤ 2*(digits n+Nat.clog 2 D)*(o.bitRead H W m s ha h).extra.2

theorem Zeroed.mount (v : Zeroed R hr hne hD price δ L O) :
    Mounted R hr hne hD price δ H O := by
  have vc := v.base.base.base
  refine ⟨v,fun W hw {_} J h => J.bitOperates H O W ha s h vc.chip hw,?_⟩
  intro W hw m
  have g := bit_relay H W m hne ha vc.chip O hw hD
  have hn := g.normal (vc.base.normal W hw m)
  have hj : 1 ≤ 5*turnFactor n a D r l :=
    Nat.mul_pos (by decide) (turnFactor_pos _ _ _ _ _)
  refine ⟨(vc.base.service (m := m) hw hj hn
    (fun d h b {_ _} hk hm => g.coupled hne R d h b hk hm)).restore,?_⟩
  intro X o h
  rw [Order.wrapperOps_eq]
  exact o.bitRead_fee H W m ha vc.chip O hw h

end PathPrinting.Forest.Arbor
