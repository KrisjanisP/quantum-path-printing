module

public import PathPrinting.PayTicket
public import PathPrinting.PayReveal
public import PathPrinting.BallSamples

@[expose] public section
noncomputable section
namespace PathPrinting
open Paid Confidence

variable {A B : Type} {Q : Pricing} {k a b : ℕ} {p : Paid A} {f : A → Paid B}

def Paid.stretch (k : ℕ) (p : Paid A) : Paid A := p.map fun z => (z.1,k*z.2)

/-- Every unit of the original invoice buys `k` units of primitive
work. The extra `a` units must already have been earned by this call. -/
def Subsidy (Q : Pricing) (k a : ℕ) (p : Paid A) :=
  Builds Q (p.map fun z => (z.1,a+k*z.2))

namespace Subsidy

theorem zero : Subsidy Q k 0 p ↔ Builds Q (stretch k p) := by
  simp only [Subsidy,stretch,zero_add]

theorem paid (hp : Builds Q p) (hk : 1 ≤ k) : Subsidy Q k 0 p :=
  zero.mpr (hp.reprice (fun z => k*z.2) (fun _ _ => Nat.le_mul_of_pos_left _ hk))

theorem ret (Q : Pricing) (k a : ℕ) (x : A) : Subsidy Q k a (Paid.ret x) := by
  simp only [Subsidy,Paid.ret,PMF.pure_map,mul_zero,add_zero]
  exact Builds.pure Q _ _

theorem mono (h : Subsidy Q k a p) (hab : a ≤ b) : Subsidy Q k b p := by
  have hh := (show Builds Q _ from h).reprice (fun z => z.2+(b-a))
    (fun _ _ => Nat.le_add_right _ _)
  unfold Subsidy
  rw [PMF.map_comp] at hh
  have he (t : ℕ) : a+t+(b-a) = b+t := by omega
  simpa only [Function.comp_def,he] using hh

theorem send (h : Subsidy Q k a p) (g : A → B) : Subsidy Q k a (p.send g) := by
  simpa only [Subsidy,Paid.send,PMF.map_comp,Function.comp_def] using
    (show Builds Q _ from h).send g

theorem seq (h : Subsidy Q k a p) (hf : ∀ x, Subsidy Q k b (f x)) :
    Subsidy Q k (a+b) (p.seq f) := by
  unfold Subsidy at h hf ⊢
  have hh := h.seq hf
  simp only [Paid.seq,PMF.bind_map,PMF.map_bind,PMF.map_comp,Function.comp_def,
    Nat.mul_add] at hh ⊢
  convert hh using 1
  congr 1
  funext x
  congr 1
  funext y
  exact Prod.ext rfl (by dsimp; omega)

theorem collect {n : ℕ} {v : Fin n → Paid A} (h : ∀ i, Subsidy Q k a (v i)) :
    Subsidy Q k (n*a) (Paid.collect n v) := by
  induction n with
  | zero => exact ret _ _ _ _
  | succ n ih =>
    rw [Paid.collect,Nat.succ_mul,Nat.add_comm (n*a)]
    exact (h 0).seq fun _ => (ih (v := fun i => v i.succ) (fun i => h i.succ)).send _

theorem row [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {μ : PMF A} (h : Takes Q a μ) (k n fee : ℕ) :
    Subsidy Q k (n*a) (chargedRow μ.toMeasure n fee) := by
  have hh := (h.row n).reprice (fun _ => n*a+k*(n*fee)) (by
    intro z hz
    obtain ⟨_,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    exact Nat.le_add_right _ _)
  simpa only [Subsidy,chargedRow,PMF.map_comp,Function.comp_def] using hh

theorem draw {μ : PMF A} (h : Takes Q a μ) (k fee : ℕ) :
    Subsidy Q k a (ticket μ fee) := by
  have hh := h.weaken (Nat.le_add_right a (k*fee))
  simpa only [Subsidy,Takes,ticket,PMF.map_comp,Function.comp_def] using hh

/-- Spend the unscaled preparation first. Only the unused fraction of
its actual bill may be transferred to its own continuation. -/
theorem absorb (h : Builds Q p)
    (hf : ∀ z ∈ p.support, Subsidy Q (k+1) (k*z.2) (f z.1)) :
    Subsidy Q (k+1) 0 (p.seq f) := by
  let g (z : A × ℕ) := (f z.1).map fun t => (t.1,k*z.2+(k+1)*t.2)
  have hh : Builds Q (p.reveal.seq g) := by
    apply h.receipt.seq_support
    intro z hz
    obtain ⟨u,hu,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    exact hf u hu
  rw [zero]
  simp only [stretch,reveal,g,Paid.seq,PMF.bind_map,PMF.map_bind,PMF.map_comp,
    Function.comp_def,Nat.mul_add,Nat.succ_mul] at hh ⊢
  convert hh using 1
  congr 1
  funext x
  congr 1
  funext y
  exact Prod.ext rfl (by dsimp; omega)

end Subsidy
end PathPrinting
