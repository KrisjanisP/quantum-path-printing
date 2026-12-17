module

public import PathPrinting.BudgetTrue

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Scheme

def sufficient (C : Scheme) (n : ℕ) :=
  2*((C.depth:ℝ)*(C.light*C.localFactor n +
    (Ten.overhead C.P+8*C.A.b.count)/C.N^14)) + 1

theorem sufficient_pos (C : Scheme) (n : ℕ) (hn : 1 ≤ C.N) :
    0 < C.sufficient n := by
  have hl := C.light_nonneg
  have ho := Ten.overhead_nonneg C.P
  have hn' : 0 < C.N := by linarith
  unfold sufficient localFactor
  positivity

theorem sufficient_limit (C : Scheme) (n : ℕ) (hn : 1 ≤ C.N)
    (hb : C.sufficient n ≤ C.B)
    (hsize : 4*(C.depth:ℝ)*C.A.b.count ≤ C.N^14) :
    (C.depth:ℝ)*(C.light*C.localFactor n+C.heavy/C.N^14) ≤ C.B := by
  have hp : 0 < C.N^14 := pow_pos (by linarith) _
  have hs : 0 < C.sufficient n := C.sufficient_pos n hn
  have hB : 0 ≤ C.B := by linarith
  have hm := mul_le_mul_of_nonneg_right hsize hB
  have hpart : 2*(C.depth:ℝ)*C.A.b.count*C.B/C.N^14 ≤ C.B/2 := by
    apply (div_le_iff₀ hp).2
    nlinarith
  have heq : (C.depth:ℝ)*(C.light*C.localFactor n+C.heavy/C.N^14) =
      (C.sufficient n-1)/2 + 2*(C.depth:ℝ)*C.A.b.count*C.B/C.N^14 := by
    unfold sufficient heavy Kit.nested
    ring
  rw [heq]
  linarith

theorem install_limit (C : Scheme) (n : ℕ) (hn : 1 ≤ C.N)
    (hsize : 4*(C.depth:ℝ)*C.A.b.count ≤ C.N^14) :
    let D := {C with B := C.sufficient n}
    0 ≤ D.B ∧ (D.depth:ℝ)*(D.light*D.localFactor n+D.heavy/D.N^14) ≤ D.B := by
  let D := {C with B := C.sufficient n}
  have hp : 0 < D.B := C.sufficient_pos n hn
  exact ⟨hp.le, D.sufficient_limit n hn (le_refl _) hsize⟩
