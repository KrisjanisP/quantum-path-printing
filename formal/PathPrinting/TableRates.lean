module

public import PathPrinting.TableKernel
public import PathPrinting.RawPrice

@[expose] public section
noncomputable section
namespace PathPrinting.Balls.Settings.Printer
open Physical Paid Forest

variable {V U : Type} {b A cap : ℕ} {α : ℝ}

def fixed (A : ℕ) := 2+9*(1+Table.scanRate A)
def tariff (b A : ℕ) (α : ℝ) := 1+tickRate b α+(3*tickRate b α+4)*(1+Table.scanRate A)

abbrev Reading (V : Type) := ((Option Bool × List V) × ℕ × ℕ) × ℕ × ℕ

/-- Walk powers, raw search calls, writes, cycles and counted table work. -/
def total (z : Reading V) := z.1.2.1 + z.1.2.2 + z.1.1.2.length + z.2.1 + z.2.2

def invoice (p : Observer.Census (Option Bool × List V)) :
    Paid (Option Bool × List V) := p.map (fun z => (z.1.1.1,total z.1))

variable {p : Observer.Census (Option Bool × List V)}

theorem Budget.affine (h : Budget b A α cap p) :
    ∀ z ∈ p.support, total z.1 ≤ fixed A + tariff b A α*z.2 := by
  intro z hz
  obtain ⟨_,hc,_,hw,ht,hs⟩ := h z hz
  unfold total fixed tariff
  have hm := Nat.mul_le_mul_right (Table.scanRate A) ht
  nlinarith

theorem Budget.bound (h : Budget b A α cap p) :
    Bound (invoice p) (fixed A + tariff b A α*cap) := by
  intro y hy
  obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
  exact (h.affine z hz).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (h z hz).2.2.1) _)

variable [Fintype V] [LinearOrder V] {c : V → ℕ} {w : ℕ} {r : ℕ}
  {R : Routes V U c w} {O : U → Word w} {B : Bank V c} {G : SimpleGraph V}
  {P : Settings} {E : P.Printer G B R O r b A α} {s t : V} {K : ℕ} {Q : Prop} {M price δ : ℝ}

/-- Changing to the combined observable cost preserves the ordered
stream, including partial timeout writes, and the same failure risk. -/
theorem Delivers.reprice (h : E.Delivers s t K M cap Q price δ) :
    let p := invoice (E.history s t K M)
    p.map Prod.fst = (P.slotLaw B r G b A α s t K M).map Prod.fst ∧
      Bound p (fixed A + tariff b A α*cap) ∧
      (Q → Meets p (Printed G s t) (fixed A + tariff b A α*price) δ) := by
  dsimp only
  refine ⟨?_,h.hard.bound,?_⟩
  · rw [← h.law]
    simp only [invoice,send,PMF.map_comp]
    rfl
  · intro q
    unfold Meets invoice Confidence.miss
    rw [PMF.toOuterMeasure_map_apply]
    refine le_trans (Confidence.miss_support ?_) (h.success q)
    intro z hz hg
    refine ⟨hg.1,?_⟩
    have hc : (total z.1:ℝ) ≤ (fixed A:ℝ) + (tariff b A α:ℝ)*z.2 := by
      exact_mod_cast h.hard.affine z hz
    exact hc.trans (add_le_add_right (mul_le_mul_of_nonneg_left hg.2 (Nat.cast_nonneg _)) _)

end PathPrinting.Balls.Settings.Printer
