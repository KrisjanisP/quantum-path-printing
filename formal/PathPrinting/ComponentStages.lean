module

public import PathPrinting.Strategy
public import PathPrinting.ReadTree

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Search

open Schedule
variable {V : Type} [Fintype V] {G : SimpleGraph V} (Q : Search G)

def testClock : Q.Test → ℕ
  | .inl t => ComponentTest.atClock t
  | .inr (i,.inl _) => 4*tick i
  | .inr (i,.inr _) => longClock i

def memberClock {r : ℕ} : MemberIndex Q.K r → ℕ
  | .inl t => ComponentTest.atClock t
  | .inr (i,_) => 4*tick i

omit [Fintype V] in
theorem testClock_steps (x : Q.Test) :
    ∃ a : ℕ, (a = 11 ∨ a = 17) ∧ Q.testSteps x = steps (Q.testClock x) a := by
  rcases x with t | ⟨i, t | t⟩
  · exact ⟨11, Or.inl rfl, rfl⟩
  · exact ⟨11, Or.inl rfl, rfl⟩
  · exact ⟨17, Or.inr rfl, rfl⟩

omit [Fintype V] in
theorem memberClock_steps {r : ℕ} (x : MemberIndex Q.K r) (n : ℕ) :
    Q.slotPrice n x = n*steps (Q.memberClock x) 11 := by
  cases x <;> rfl

omit [Fintype V] in
theorem testClock_ge (x : Q.Test) : 2 ≤ Q.testClock x := by
  rcases x with t | ⟨i, t | t⟩
  · exact ComponentTest.atClock_ge t
  · change 2 ≤ 4 * tick i
    have := tick_ge i
    omega
  · change 2 ≤ longClock i
    have := tick_ge i
    unfold longClock
    omega

omit [Fintype V] in
theorem memberClock_ge {r : ℕ} (x : MemberIndex Q.K r) : 2 ≤ Q.memberClock x := by
  rcases x with t | ⟨i, t⟩
  · exact ComponentTest.atClock_ge t
  · change 2 ≤ 4 * tick i
    have := tick_ge i
    omega

omit [Fintype V] in
theorem rowClock_ge (x : Q.Row) : 2 ≤ longClock x.1 := by
  have := tick_ge x.1
  unfold longClock
  omega

def ClocksWithin (B : ℝ) : Prop :=
  (∀ x : Q.Test, (Q.testClock x : ℝ) ≤ B) ∧
  (∀ r (x : MemberIndex Q.K r), (Q.memberClock x : ℝ) ≤ B) ∧
  ∀ x : Q.Row, (longClock x.1 : ℝ) ≤ B

omit [Fintype V] in
theorem clocksWithin {B : ℝ} (h : (longClock Q.K : ℝ) ≤ B) : Q.ClocksWithin B := by
  have bound (i : Fin (Q.K+1)) : tick i ≤ tick Q.K := by
    unfold tick
    exact Nat.pow_le_pow_right (by omega) (by have := i.isLt; omega)
  have hb (i : Fin (Q.K+1)) : longClock i ≤ longClock Q.K := by
    unfold longClock
    exact Nat.mul_le_mul_left _ (bound i)
  have hc (i : Fin (Q.K+1)) : 4*tick i ≤ longClock Q.K := by
    unfold longClock
    have := bound i
    omega
  have ht (t : Index Q.K) : ComponentTest.atClock t ≤ longClock Q.K := by
    unfold ComponentTest.atClock
    split
    · exact hc t.1
    · have := hc t.1
      omega
  refine ⟨?_, ?_, ?_⟩
  · intro x
    rcases x with t | ⟨i, t | t⟩
    · exact (by exact_mod_cast ht t : (ComponentTest.atClock t : ℝ) ≤ longClock Q.K).trans h
    · change ((4*tick i : ℕ) : ℝ) ≤ B
      exact (by exact_mod_cast hc i : ((4*tick i : ℕ) : ℝ) ≤ longClock Q.K).trans h
    · exact (by exact_mod_cast hb i : (longClock i : ℝ) ≤ longClock Q.K).trans h
  · intro r x
    rcases x with t | ⟨i, t⟩
    · exact (by exact_mod_cast ht t : (ComponentTest.atClock t : ℝ) ≤ longClock Q.K).trans h
    · change ((4*tick i : ℕ) : ℝ) ≤ B
      exact (by exact_mod_cast hc i : ((4*tick i : ℕ) : ℝ) ≤ longClock Q.K).trans h
  · intro x
    exact (by exact_mod_cast hb x.1 : (longClock x.1 : ℝ) ≤ longClock Q.K).trans h

end PathPrinting.Forest.Search
