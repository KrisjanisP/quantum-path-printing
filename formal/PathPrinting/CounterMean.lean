module

public import PathPrinting.Counter
public import PathPrinting.SeedMean
public import PathPrinting.Depth

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.CutPlan

open SimpleGraph Hash Finset SeedWalk
variable {V : Type} {G : SimpleGraph V} (Q : CutPlan G)
  {u z stride : ℕ} (e : Torus u ≃ Seed Q.r × Bits z)

lemma avg_sum {A B : Type} [Fintype A] [Fintype B] (g : A → B → ℝ) :
    avg (fun a => ∑ b, g a b) = ∑ b, avg (fun a => g a b) := by
  unfold avg
  rw [sum_comm, sum_div]

theorem mean_hits (hQ : Q.Valid) (k : Fin (Q.m+1)) :
    avg (fun w : Coins u stride Q.L => Q.multiplicity (seeds e w) k) =
      Q.L * (Q.route.length : ℝ) / Q.h k := by
  unfold multiplicity
  rw [avg_sum]
  have h (j : Fin Q.L) :
      avg (fun w : Coins u stride Q.L => hits (Q.segment Q.route) (Q.bucket k)
        (seeds e w j)) = Q.route.length * (1 / (Q.h k : ℝ)) := by
    rw [seed_avg e j (hits _ _),avg,sum_hits hQ.bits]
    have hcard : (Fintype.card (Seed Q.r) : ℝ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    rw [hitMean,Q.segment_card Q.route hQ.path,Q.rate_eq hQ k (Nat.le_of_lt_succ k.isLt)]
    field_simp
  simp only [h,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

def expected := Q.N^6 * ∑ k : Fin (Q.m+1), (Q.h k + Q.L*Q.route.length)

/-- Exact unconditional mean. Different positions are correlated. Only
their single-slot uniform marginals enter this identity. -/
theorem mean_envelope (hQ : Q.Valid) :
    avg (fun w : Coins u stride Q.L => Q.envelope (seeds e w)) = (Q.expected : ℝ) := by
  unfold envelope expected
  rw [avg_sum,Nat.cast_mul,Nat.cast_sum,mul_sum]
  apply sum_congr rfl
  intro k _
  have hpos : (Q.h k:ℝ) ≠ 0 := by
    exact_mod_cast (Q.h_pos hQ k (Nat.le_of_lt_succ k.isLt)).ne'
  have he (f : Coins u stride Q.L → ℝ) (a : ℝ) :
      avg (fun w => a * (1 + f w)) = a * (1 + avg f) := by
    have h1 := avg_const (A := Coins u stride Q.L) 1
    unfold avg at h1 ⊢
    rw [← mul_sum, sum_add_distrib, mul_div_assoc, add_div, h1]
  rw [he,Q.mean_hits e hQ,H,Nat.cast_mul,Nat.cast_add,Nat.cast_mul]
  field_simp

theorem expectation_guard {T : ℕ} (hd : Q.route.length ≤ T) (hh : ∀ i, Q.h i ≤ 32*Q.L*T)
    (hm : Q.m+1 ≤ 5*Q.N) (hl : Q.L ≤ Q.N^2) (hn : 17 ≤ Q.N) :
    16*Q.expected ≤ Q.N^12*T := by
  have hsum : (∑ k : Fin (Q.m+1), (Q.h k + Q.L*Q.route.length)) ≤
      5*Q.N * (33*Q.N^2*T) := by
    calc
      _ ≤ ∑ _k : Fin (Q.m+1), 33*Q.L*T := by
        apply sum_le_sum
        intro k _
        exact (Nat.add_le_add (hh k) (Nat.mul_le_mul_left Q.L hd)).trans (by ring_nf; omega)
      _ = (Q.m+1) * (33*Q.L*T) := by simp
      _ ≤ _ := Nat.mul_le_mul hm (Nat.mul_le_mul_right T (Nat.mul_le_mul_left _ hl))
  have h3 : 2640 ≤ Q.N^3 := le_trans (by decide : 2640 ≤ 17^3) (Nat.pow_le_pow_left hn 3)
  calc
    16*Q.expected ≤ 16*(Q.N^6*(5*Q.N*(33*Q.N^2*T))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hsum)
    _ = 2640 * (Q.N^9*T) := by ring
    _ ≤ Q.N^3 * (Q.N^9*T) := Nat.mul_le_mul_right _ h3
    _ = _ := by ring

variable [Fintype V] {s t : V}

theorem scheme_mean (p : G.Walk s t) (hp : p.IsPath) (T a : ℕ)
    (hT : 0 < T) (hl : p.length ≤ T) (hu : T ≤ 8*p.length)
    (hn : a+17 ≤ Nat.clog 2 (Fintype.card V)) :
    let R := scheme p T a
    16*R.expected ≤ R.N^12*T := by
  obtain ⟨_,hm,hL,hN⟩ := scheme_depth p hp T a hu hn
  exact (scheme p T a).expectation_guard hl (scheme_start p T a hT) hm hL hN

end PathPrinting.Forest.CutPlan
