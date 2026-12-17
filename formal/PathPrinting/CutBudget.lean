module

public import PathPrinting.FilterScene
public import PathPrinting.ScaleRange

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.CutPlan

open SimpleGraph SeedWalk

theorem levels_width (n T a : ℕ) (ht : T ≤ 8*n) (ha : a+17 ≤ Nat.clog 2 n) :
    let j := baseLog n
    let b := startLog n a T
    (b+j-1)/j + 1 ≤ 2^(3*j) ∧ listSize n a * (3*j) ≤
      3*(10+2*(a+7))*Nat.clog 2 n := by
  intro j b
  obtain ⟨hj,hmin,hu⟩ := baseLog_spec n (by omega)
  have hb : b ≤ hashBits n :=
    start_bound n T (listSize n a) (by omega) ht (listSize_le n a ha)
  have hd := depth_guard (Nat.clog 2 n) b (2^j) (by omega) hb hmin
  have depth := scale_depth b j hj hd
  constructor
  · have hp : 0 < (2^j)^3 := by positivity
    rw [Nat.mul_comm 3 j, pow_mul]
    omega
  have bits := count_bits n j a hj hu
  unfold spacing at bits
  rw [Nat.clog_pow 2 _ (by decide)] at bits
  change count n j a * (3*j) ≤ _
  nlinarith

theorem levels_card {V : Type} [Fintype V] {G : SimpleGraph V} {s t : V}
    (p : G.Walk s t) (T a : ℕ) (ht : T ≤ 8*Fintype.card V)
    (ha : a+17 ≤ Nat.clog 2 (Fintype.card V)) :
    let Q := scheme p T a
    Fintype.card (Fin Q.L → Fin (Q.m+1)) ≤
      2^((3*(10+2*(a+7)))*Nat.clog 2 (Fintype.card V)) := by
  let j := baseLog (Fintype.card V)
  obtain ⟨hm,hbits⟩ := levels_width _ _ _ ht ha
  dsimp only
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  calc
    _ ≤ (2^(3*j)) ^ (scheme p T a).L := Nat.pow_le_pow_left hm _
    _ = 2^((scheme p T a).L * (3*j)) := by rw [← pow_mul, Nat.mul_comm]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hbits

def policyWidth (a : ℕ) := tapeWidth a + 3*(10+2*(a+7)) + 4

theorem policy_card {V : Type} [Fintype V] {G : SimpleGraph V} {s t : V}
    (p : G.Walk s t) (T a : ℕ) (ht : T ≤ 8*Fintype.card V)
    (ha : a+17 ≤ Nat.clog 2 (Fintype.card V)) :
    let Q := scheme p T a
    Fintype.card (Option (Q.CutTape × (Fin Q.L → Fin (Q.m+1)) × Option (Sym2 V))) ≤
      2^(policyWidth a * Nat.clog 2 (Fintype.card V)) := by
  classical
  let u := Nat.clog 2 (Fintype.card V)
  let Q := scheme p T a
  let w := 3*(10+2*(a+7))
  have hu : 1 ≤ u := by dsimp [u]; omega
  have hc : Fintype.card Q.CutTape ≤ 2^(tapeWidth a * u) := by
    have h := tape_card p T a ha
    rw [Fintype.card_prod] at h
    have hpos : 1 ≤ Fintype.card (DirectionTape (Fintype.card V) a) := by
      exact Fintype.card_pos
    have := Nat.le_mul_of_pos_right (Fintype.card Q.CutTape) hpos
    exact this.trans h
  have hl : Fintype.card (Fin Q.L → Fin (Q.m+1)) ≤ 2^(w*u) :=
    levels_card p T a ht ha
  have hs : Fintype.card (Sym2 V) ≤ Fintype.card V * Fintype.card V := by
    simpa using Fintype.card_le_of_surjective
      (Sym2.mk.uncurry : V × V → Sym2 V) Sym2.mk_surjective
  have hn : Fintype.card V ≤ 2^u := Nat.le_pow_clog (by decide) _
  have hs' : Fintype.card (Sym2 V) ≤ 2^(2*u) := by
    calc
      _ ≤ Fintype.card V * Fintype.card V := hs
      _ ≤ 2^u * 2^u := Nat.mul_le_mul hn hn
      _ = 2^(2*u) := by rw [show 2*u = u*2 by omega, pow_mul, pow_two]
  have ho : Fintype.card (Option (Sym2 V)) ≤ 2^(3*u) := by
    rw [Fintype.card_option]
    have hp : 1 ≤ 2^(2*u) := Nat.succ_le_of_lt (by positivity)
    calc
      _ ≤ 2 * 2^(2*u) := by omega
      _ = 2^(1+2*u) := by rw [pow_add]; simp
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have hpos : 1 ≤ Fintype.card (Q.CutTape × (Fin Q.L → Fin (Q.m+1)) × Option (Sym2 V)) := by
    exact Fintype.card_pos
  dsimp only
  rw [Fintype.card_prod Q.CutTape _, Fintype.card_prod (Fin Q.L → Fin (Q.m+1)) _] at hpos
  change Fintype.card (Option (Q.CutTape × (Fin Q.L → Fin (Q.m+1)) × Option (Sym2 V))) ≤ _
  rw [Fintype.card_option, Fintype.card_prod Q.CutTape _,
    Fintype.card_prod (Fin Q.L → Fin (Q.m+1)) _]
  calc
    _ ≤ 2 * (Fintype.card Q.CutTape * (Fintype.card (Fin Q.L → Fin (Q.m+1)) *
          Fintype.card (Option (Sym2 V)))) := by omega
    _ ≤ 2 * (2^(tapeWidth a*u) * (2^(w*u) * 2^(3*u))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul hc (Nat.mul_le_mul hl ho))
    _ = 2^(1 + (tapeWidth a*u + w*u + 3*u)) := by simp [pow_add, Nat.mul_assoc]
    _ ≤ _ := by
      apply Nat.pow_le_pow_right (by decide)
      dsimp [policyWidth, w, u] at *
      nlinarith

end PathPrinting.Forest.CutPlan
