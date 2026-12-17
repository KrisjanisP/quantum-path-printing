module

public import PathPrinting.ParityTable

@[expose] public section
noncomputable section
namespace PathPrinting.Hidden.Parity
variable {r q b : ℕ}

/-- In the exceptional row every draw can matter. In a row from the
opposite class just one rival index can matter, so charge r times as much. -/
def charge (w : Row r) (k : Option (Key r q b)) (d : Draw r q b) : ℝ :=
  if k.map Prod.fst = some w then rate d.2.1 (k.map Prod.snd)
  else if k.map Prod.fst = some (other w d.1) then r * rate d.2.2 (k.map Prod.snd)
  else 0

theorem charge_nonneg (w : Row r) (k : Option (Key r q b)) (d : Draw r q b) :
    0 ≤ charge w k d := by
  unfold charge
  split_ifs
  · exact rate_nonneg _ _
  · exact mul_nonneg (Nat.cast_nonneg _) (rate_nonneg _ _)
  · exact le_rfl

theorem charge_sum (w : Row r) (k : Option (Key r q b)) :
    ∑ d, charge w k d ≤ 2*(r:ℝ)*(q*b)*b := by
  let s := k.map Prod.snd
  have hs := rate_sum s
  have bound : (r:ℝ) * ((q:ℝ)*b * ∑ a, rate a s) ≤ 2*(r:ℝ)*(q*b)*b := by
    calc
      _ ≤ (r:ℝ) * ((q:ℝ)*b * (2*b)) := by gcongr
      _ = _ := by ring
  by_cases hw : k.map Prod.fst = some w
  · simp only [charge,hw,↓reduceIte]
    rw [Fintype.sum_prod_type]
    dsimp only
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      Fintype.sum_prod_type]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
      Nat.cast_mul,nsmul_eq_mul,← Finset.mul_sum]
    exact bound
  · by_cases he : ∃ j, k.map Prod.fst = some (other w j)
    · obtain ⟨j,hj⟩ := he
      rw [Fintype.sum_prod_type,Finset.sum_eq_single j]
      · simp only [charge,hj,Option.some.injEq,other_ne,↓reduceIte]
        rw [Fintype.sum_prod_type]
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
          Nat.cast_mul,nsmul_eq_mul,← Finset.mul_sum]
        exact (mul_left_comm _ _ _).le.trans bound
      · intro i _ hi
        have hne : k.map Prod.fst ≠ some (other w i) :=
          fun h => hi (congrArg Prod.snd (Option.some.inj (h.symm.trans hj)))
        simp [charge,hw,hne]
      · simp
    · push Not at he
      simp [charge,hw,he]
      positivity

def direct_site (q b : ℕ) : Local (fun x : Tape q b => peek x) where
  site := some
  agree := fun _ _ _ h => h

theorem charge_product (x : Tape q b) (a c c' k : Site q b) (w : Row r) (j : Fin r)
    (h : peek x k ≠ peek (move (x,a)) k) :
    ((r*b:ℕ):ℝ) ≤ charge w (some (w,k)) (j,a,c) *
      charge (other w j) (some (w,k)) (w.2,c',old (x,a)) := by
  have ho : other (other w j) w.2 = w := by simp [other]
  have hp := (direct_site q b).product (x,a) k h
  simp only [direct_site] at hp
  simp only [charge,Option.map_some,eq_self,↓reduceIte,Option.some.injEq,
    (other_ne w j).symm,ho,Nat.cast_mul]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)

end PathPrinting.Hidden.Parity
