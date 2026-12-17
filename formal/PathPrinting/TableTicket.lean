module

public import PathPrinting.TableRecord
public import PathPrinting.BallOnline

@[expose] public section
noncomputable section
namespace PathPrinting.Balls
open Physical Paid Forest

variable {V U : Type} [Fintype V] [LinearOrder V] {c : V → ℕ} {w : ℕ}
  {R : Routes V U c w} {O : U → Word w} {B : Bank V c} {r b A : ℕ} {α δ : ℝ}
  {P : Settings} {G : SimpleGraph V}

namespace Settings.Printer

/-- Resource bounds at every supported outcome of the same execution.
The table counter excludes sorting, codecs, node internals and bit costs. -/
def Budget (b A : ℕ) (α : ℝ) (cap : ℕ)
    (p : Observer.Census (Option Bool × List V)) : Prop :=
  ∀ z ∈ p.support,
    z.1.1.1.1 ≠ some false ∧ z.1.1.2.1 + z.1.1.2.2 ≤ z.2 ∧ z.2 ≤ cap ∧
    z.1.1.1.2.length ≤ 2 + tickRate b α*z.2 ∧
    z.1.2.1 ≤ 9 + (3*tickRate b α+4)*z.2 ∧ z.1.2.2 ≤ z.1.2.1 * Table.scanRate A

structure Delivers (E : P.Printer G B R O r b A α) (s t : V) (K : ℕ) (M : ℝ)
    (cap : ℕ) (Q : Prop) (price δ : ℝ) : Prop where
  clock : P.timer r b A α (Fintype.card V) K M ≤ cap
  law : ((E.history s t K M).send Prod.fst).send Prod.fst = P.slotLaw B r G b A α s t K M
  hard : Budget b A α cap (E.history s t K M)
  success : Q → Meets (E.history s t K M) (fun z => Printed G s t z.1.1) price δ

theorem deliver (E : P.Printer G B R O r b A α) (hc : ∀ v, 0 < c v)
    (hr : 0 < r) (ha : 1 ≤ A) (s t : V) (K : ℕ) (M : ℝ)
    {cap : ℕ} {Q : Prop} {price : ℝ}
    (ht : P.timer r b A α (Fintype.card V) K M ≤ cap)
    (hp : Q → Meets (P.slotLaw B r G b A α s t K M) (Printed G s t) price δ) :
    E.Delivers s t K M cap Q price δ := by
  have hl := E.ledger hc hr ha s t K M
  refine ⟨ht,hl.erase,?_,?_⟩
  · intro z hz
    have h1 : (z.1.1,z.2) ∈ ((E.history s t K M).send Prod.fst).support :=
      (PMF.mem_support_map_iff _ _ _).mpr ⟨z,hz,rfl⟩
    have h2 : (z.1.1.1,z.2) ∈ (((E.history s t K M).send Prod.fst).send Prod.fst).support :=
      (PMF.mem_support_map_iff _ _ _).mpr ⟨_,h1,rfl⟩
    rw [E.project] at h2
    have he := P.console_halts G B hc hr ha b α s t _ _ h2
    obtain ⟨hu,hv⟩ := E.counts hc hr ha s t K M z hz
    rw [cycleFuel_eq] at hu
    exact ⟨he,(hl.charged _ h1).1,(hl.charged _ h1).2.trans ht,hl.writes _ h1,hu,hv⟩
  · intro h
    have hh := hl.meets (hp h)
    unfold Meets send Confidence.miss at hh
    rw [PMF.toOuterMeasure_map_apply] at hh
    exact hh

end Settings.Printer
end PathPrinting.Balls
