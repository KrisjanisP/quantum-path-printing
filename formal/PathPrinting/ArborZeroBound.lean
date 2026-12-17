module

public import PathPrinting.ArborZeroFeed
public import PathPrinting.ArborFullSuite

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor
open Physical

variable {n a D r l j K M : ℕ} {s t : Fin n} {ha : a+22 ≤ digits n}
  {G : SimpleGraph (Fin n)} {hr : G.Reachable s t}
  {R : Rig s t ha D} {hne : s ≠ t} {hD : D ≤ population n}
  {price : ℕ → ℝ} {cap δ : ℝ} {p : Paid (Meter n)}

def Meter.Restored (a D l j : ℕ) (time : ℝ) (z : Meter n) : Prop :=
  z.Pays a D l j time ∧ ∀ Q request,
    let Q' := stretch (1+2*(digits n+Nat.clog 2 D)) Q
    (z.resetCost a D Q request : ℝ) ≤
      (multiplier (digits n) l (loading n D (stretch j Q'))
        (pencil (digits n)) (bump n Q' request) : ℝ)*time +
        startup (population n) a (bump n Q' request)

/-- In both clauses the address sweeps, blank tests and arithmetic
writes are charged on the same history as the reported output. -/
theorem Metered.reset (v : Metered hr ha D l K M j price cap δ p) :
    (∀ y ∈ p.support, y.1.Restored a D l j (cap+1)) ∧
      (G.dist s t ≤ K → p.Meets
        (fun z => Printed G s t z.1 ∧ z.Restored a D l j (price (G.dist s t)))
        (price (G.dist s t)) δ) := by
  refine ⟨fun y hy => ⟨(v.support y hy).1,(v.support y hy).1.reset_bound⟩,?_⟩
  intro hk
  refine le_trans (Confidence.miss_support ?_) (v.success hk)
  rintro y _ ⟨⟨hp,hb⟩,ht⟩
  exact ⟨⟨hp,hb,hb.reset_bound⟩,ht⟩

variable {A T Z : Type} [Fintype A] [DecidableEq A] [Fintype Z]
  {B : Adapter (Fin n) A (Nat.clog 2 D) r l} {O : A → Word r}
  {P : Selector.Pinout (digits n) B} {C : Chip (naming n) B T Z}
  {L : Ingress.Leads P C}

theorem Reflected.ground (v : Reflected R hr hne hD price δ L O)
    (W : Word (digits n+Nat.clog 2 D) → Word r) (hw : ∀ i, W (P.address i) = O i)
    (m : Scratch (digits n)) :
    Feed.Service R hr hne hD price δ l (turnFactor n a D r l) (grounded L W m hne ha) ∧
    (∀ {X : Type} (o : Order n a X) (h : o.Ready),
      o.resetFee (Ingress.resetKey P s) h ≤
        2*(digits n+Nat.clog 2 D)*(o.zeroRead L W m s ha h).extra.2) := by
  refine ⟨?_,fun o h => o.zeroRead_fee L W m ha v.base.base.chip O hw h⟩
  rw [grounded_eq L W m hne ha v.base.base.chip O hw]
  exact v.run W hw m

end PathPrinting.Forest.Arbor
