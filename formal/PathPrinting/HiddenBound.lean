module

public import PathPrinting.HiddenCost
public import PathPrinting.HiddenTree
public import PathPrinting.RivalBound

@[expose] public section
namespace PathPrinting.Hidden
open Adversary

variable {m b T : ℕ} {I A R : Type} {O : Tape m b → I → A}

theorem classical_bound (p : Local O) (hb : 0 < b) (answer : Tape m b → R)
    (hne : ∀ z : Pair m b, answer z.1 ≠ answer (move z)) (d : PMF (Tree I A R T))
    (h : ∀ x, Wins d (O x) (answer x)) : m*b ≤ 6*T := by
  have : Nonempty (Fin b) := ⟨⟨0,hb⟩⟩
  have hr := Tree.randomized O answer ((m:ℝ)*b) 1 (by positivity)
    (fun t => by rw [mul_one]; exact Tree.total p t answer hne) d h
  rw [mul_one] at hr
  exact_mod_cast hr

variable {H J : Type} [Fintype I] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup J] [InnerProductSpace ℂ J]

theorem quantum_bound (p : Local O) (hm : 0 < m) (hb : 0 < b) (answer : Tape m b → R)
    (hne : ∀ z : Pair m b, answer z.1 ≠ answer (move z)) (c : Circuit I A H J R)
    (h : ∀ x, c.Wins T (O x) (answer x)) : (m:ℝ)*Real.sqrt b ≤ 72*T := by
  have : Nonempty (Fin b) := ⟨⟨0,hb⟩⟩
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  have hr := tariff_bound p.tariff hb answer hne c h
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Nat.cast_mul] at hr
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (b:ℝ))
  linarith

end PathPrinting.Hidden
