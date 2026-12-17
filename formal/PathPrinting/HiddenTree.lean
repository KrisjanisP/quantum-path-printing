module

public import PathPrinting.HiddenPair
public import PathPrinting.RivalTree

@[expose] public section
namespace PathPrinting.Hidden

open scoped BigOperators

variable {I A R : Type} {m b T : ℕ}

private def siteHit (s : Option (Site m b)) (a : Site m b) : ℝ :=
  if s = some a then 1 else 0

private theorem siteHit_nonneg (s : Option (Site m b)) (a : Site m b) :
    0 ≤ siteHit s a := by
  unfold siteHit
  split <;> norm_num

private theorem sum_siteHit (s : Option (Site m b)) : ∑ a, siteHit s a ≤ 1 := by
  cases s <;> simp [siteHit]

theorem Tree.total {O : Tape m b → I → A} (p : Local O) (d : Tree I A R T)
    (answer : Tape m b → R) (hne : ∀ z : Pair m b, answer z.1 ≠ answer (move z)) :
    2 * ((m:ℝ)*b) * (∑ x, win (d.run (O x)) (answer x)) ≤
      (Fintype.card (Tape m b) : ℝ) * ((m:ℝ)*b + 2*T) := by
  let fee : Pair m b → I → ℝ := fun z i => siteHit (p.site i) z.2
  have hcover (z : Pair m b) (i : I) (h : O z.1 i ≠ O ((swap m b) z).1 i) :
      1 ≤ fee z i + fee ((swap m b) z) i := by
    change 1 ≤ siteHit (p.site i) z.2 + siteHit (p.site i) (old z)
    rcases p.cover z i h with h₁ | h₂
    · rw [show siteHit (p.site i) z.2 = 1 by simp [siteHit, h₁]]
      exact le_add_of_nonneg_right (siteHit_nonneg _ _)
    · rw [show siteHit (p.site i) (old z) = 1 by simp [siteHit, h₂]]
      exact le_add_of_nonneg_left (siteHit_nonneg _ _)
  simpa only [Site, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, mul_one] using
    Tree.weighted O answer (swap m b) fee 1 (by norm_num) (fun z i => siteHit_nonneg _ _)
      (fun x i => sum_siteHit _) hcover hne d

end PathPrinting.Hidden
