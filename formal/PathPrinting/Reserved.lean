module

public import PathPrinting.Fees

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.CutPlan

open SimpleGraph

variable {V : Type} [Fintype V] {G : SimpleGraph V} {Q : CutPlan G}
  {r L : ℕ} (σ : Q.Seeds) (c : V → ℕ)

theorem bill_nonneg (x : V) (s : Stack r L) : 0 ≤ bill σ c x s := by
  unfold bill
  exact add_nonneg (add_nonneg (baseAt_nonneg σ c x _) (baseAt_nonneg σ c x _))
    (baseAt_nonneg σ c x _)

theorem reserve_nonneg (x : V) (s : Stack r L) : 0 ≤ reserve σ c x s := by
  induction s with
  | nil => simp [reserve]
  | cons a s ih =>
    simp only [reserve]
    have hb := bill_nonneg σ c x s
    positivity

theorem bill_move {x y : V} (s : Stack r L)
    (h : (Q.graph σ x s.length).Reachable x y) :
    bill σ c x s = bill σ c y s := by
  unfold bill
  rw [baseAt_move σ c h le_rfl, baseAt_move σ c h (latest_le s),
    baseAt_move σ c h (readLevel_le s)]

theorem reserve_move {x y : V} (s : Stack r L)
    (h : (Q.graph σ x s.length).Reachable x y) :
    reserve σ c x s = reserve σ c y s := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    have hs : (Q.graph σ x s.length).Reachable x y :=
      h.mono (Q.graph_step σ x s.length)
    simp only [reserve]
    rw [ih hs, bill_move σ c s hs]

theorem Calls.entry_fee (C : Q.Calls r L) (s : Stack r L) (A : Q.Stamps)
    (x : V) (n : ℕ) (hn : n ≤ 1 + Q.L*Q.N^16) :
    C.queryLoad σ c ⟨.enter,s,A,x⟩ + 2*n*bill σ c x s ≤ fee σ c (s,x) := by
  have h0 := baseAt_nonneg σ c x s.length
  have h1 := baseAt_nonneg σ c x (latest s)
  have h2 := baseAt_nonneg σ c x (readLevel s)
  have hb : 0 ≤ bill σ c x s := bill_nonneg σ c x s
  have hp0 : baseAt σ c x s.length ≤ bill σ c x s := by unfold bill; linarith
  have hp1 : baseAt σ c x (latest s) ≤ bill σ c x s := by unfold bill; linarith
  have hp2 : baseAt σ c x (readLevel s) ≤ bill σ c x s := by unfold bill; linarith
  have hscan : (C.scansUsed s A x : ℝ) ≤ Q.scanLimit := by
    exact_mod_cast C.scansUsed_le s A x
  have hn' : (n : ℝ) ≤ (1 + Q.L*Q.N^16 : ℕ) := by exact_mod_cast hn
  have hA := mul_le_mul_of_nonneg_left hp0
    (show (0:ℝ) ≤ (Q.scanLimit : ℝ)+1 by positivity)
  have hB := mul_le_mul_of_nonneg_left hp1
    (show (0:ℝ) ≤ (3*L+1 : ℕ) by positivity)
  have hC := mul_le_mul_of_nonneg_left hp2 (show (0:ℝ) ≤ 4 by norm_num)
  have hscan' : ((C.scansUsed s A x : ℝ)+1)*baseAt σ c x s.length ≤
      ((Q.scanLimit : ℝ)+1)*baseAt σ c x s.length :=
    mul_le_mul_of_nonneg_right (by linarith) h0
  have hn'' : 2*(n:ℝ)*bill σ c x s ≤
      2*(1 + Q.L*Q.N^16 : ℕ)*bill σ c x s :=
    mul_le_mul_of_nonneg_right (by linarith) hb
  change (if s.length = Q.m then 0 else
    ((C.scansUsed s A x : ℝ)+1)*baseAt σ c x s.length +
      (3*L+1 : ℕ)*baseAt σ c x (latest s) + 4*baseAt σ c x (readLevel s)) +
      2*n*bill σ c x s ≤ Q.feeFactor L * bill σ c x s
  unfold feeFactor
  split <;> nlinarith

end PathPrinting.Forest.CutPlan
