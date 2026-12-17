module

public import PathPrinting.HiddenPair
public import PathPrinting.RivalCost

@[expose] public section
noncomputable section
namespace PathPrinting.Hidden
open Adversary

variable {m b : ℕ} {I A : Type}

/-- Give unit weight to a query in the selected row, and another b
units at the proposed location. This charges all aliases together. -/
def rate (a : Site m b) (s : Option (Site m b)) : ℝ :=
  (if s.map Prod.fst = some a.1 then 1 else 0) + (if s = some a then b else 0)

theorem rate_nonneg (a : Site m b) (s : Option (Site m b)) : 0 ≤ rate a s := by
  unfold rate
  split <;> split <;> positivity

theorem rate_sum (s : Option (Site m b)) : ∑ a, rate a s ≤ 2*(b:ℝ) := by
  unfold rate
  rw [Finset.sum_add_distrib]
  cases s with
  | none => simp
  | some a =>
    conv_lhs => lhs; rw [Fintype.sum_prod_type]
    simp [two_mul]

variable {O : Tape m b → I → A}

theorem Local.product (p : Local O) (z : Pair m b) (i : I) (h : O z.1 i ≠ O (move z) i) :
    (b:ℝ) ≤ rate z.2 (p.site i) * rate (old z) (p.site i) := by
  have hr (a c : Site m b) (e : a.1 = c.1) :
      (b:ℝ) ≤ rate a (some a) * rate c (some a) := by
    simp only [rate,Option.map_some,eq_self,↓reduceIte,e]
    split <;> nlinarith
  rcases p.cover z i h with h | h
  · rw [h]
    exact hr _ _ rfl
  · rw [h,mul_comm]
    exact hr _ _ rfl

theorem Local.tariff (p : Local O) :
    Tariff O (swap m b) (fun z i => rate z.2 (p.site i)) (2*b) b :=
  ⟨fun _ _ => rate_nonneg _ _,fun _ _ => rate_sum _,p.product⟩

end PathPrinting.Hidden
