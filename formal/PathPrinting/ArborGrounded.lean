module

public import PathPrinting.ArborZeroBound

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor
open Physical

variable {n a D r l K M j : ℕ} {s t : Fin n} {ha : a+22 ≤ digits n}
  {G : SimpleGraph (Fin n)} {hr : G.Reachable s t}
  {R : Rig s t ha D} {hne : s ≠ t} {hD : D ≤ population n}
  {price : ℕ → ℝ} {cap δ : ℝ} {p : Paid (Meter n)}

structure RestoredRun (hr : G.Reachable s t) (ha : a+22 ≤ digits n) (D l K M j : ℕ)
    (price : ℕ → ℝ) (cap δ : ℝ) (p : Paid (Meter n)) : Prop where
  base : Metered hr ha D l K M j price cap δ p
  support : ∀ y ∈ p.support, y.1.Restored a D l j (cap+1)
  success : G.dist s t ≤ K → p.Meets
    (fun z => Printed G s t z.1 ∧ z.Restored a D l j (price (G.dist s t)))
    (price (G.dist s t)) δ

theorem Metered.restore (v : Metered hr ha D l K M j price cap δ p) :
    RestoredRun hr ha D l K M j price cap δ p :=
  ⟨v,v.reset.1,v.reset.2⟩

structure Feed.Restored (R : Rig s t ha D) (hr : G.Reachable s t) (hne : s ≠ t)
    (hD : D ≤ population n) (price : ℕ → ℝ) (δ : ℝ) (l j : ℕ) (f : Feed s t ha D) : Prop where
  normal : Normal f
  volume : ∀ (d : Dirty s t ha D) (g : Normal f) K (hk : K ≤ population n)
    M (hm : M ≤ 2*(population n)^2),
    let V := Terminal.volume G s (seats n D)
    V ≤ M → RestoredRun hr ha D l K M j
      (fun i => powerRate (population n) * Real.sqrt ((i:ℝ)*V))
      (logPrice (population n) * Real.sqrt ((K:ℝ)*M)) δ (meter hne R d f g hk hm)
  fixed : ∀ (d : Dirty s t ha D) (g : Normal f) K (hk : K ≤ population n),
    RestoredRun hr ha D l K (2*D*population n) j price (price K) δ
      (meter hne R d f g hk (mass_room hD))

theorem Feed.Service.restore {f : Feed s t ha D} (v : Service R hr hne hD price δ l j f) :
    Feed.Restored R hr hne hD price δ l j f :=
  ⟨v.normal,fun d g K hk M hm h => (v.volume d g K hk M hm h).restore,
    fun d g K hk => (v.fixed d g K hk).restore⟩

variable {A T Z : Type} [Fintype A] [DecidableEq A] [Fintype Z]
  {B : Adapter (Fin n) A (Nat.clog 2 D) r l} {O : A → Word r}
  {P : Selector.Pinout (digits n) B} {C : Chip (naming n) B T Z}
  {L : Ingress.Leads P C}

/-- Restore the zero address around both full turns and the final fetch.
The history still includes exactly the old oracle charges. -/
structure Zeroed (R : Rig s t ha D) (hr : G.Reachable s t) (hne : s ≠ t)
    (hD : D ≤ population n) (price : ℕ → ℝ) (δ : ℝ)
    (L : Ingress.Leads P C) (O : A → Word r) : Prop where
  base : Reflected R hr hne hD price δ L O
  run : ∀ W : Word (digits n+Nat.clog 2 D) → Word r, (∀ x, W (P.address x) = O x) →
    ∀ m, Feed.Restored R hr hne hD price δ l (turnFactor n a D r l) (grounded L W m hne ha) ∧
      ∀ {X : Type} (o : Order n a X) (h : o.Ready),
        o.resetFee (Ingress.resetKey P s) h ≤
          2*(digits n+Nat.clog 2 D)*(o.zeroRead L W m s ha h).extra.2

theorem Reflected.zero (v : Reflected R hr hne hD price δ L O) :
    Zeroed R hr hne hD price δ L O :=
  ⟨v,fun W hw m => ⟨(v.ground W hw m).1.restore,(v.ground W hw m).2⟩⟩

end PathPrinting.Forest.Arbor
