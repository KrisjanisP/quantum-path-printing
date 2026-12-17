module

public import PathPrinting.LivePower

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

open SimpleGraph Hash SeedWalk

theorem Terminal.scaleCall_range {V : Type} [Fintype V] (G : SimpleGraph V)
    (s t : V) (c : V → ℕ) {K M : ℕ} (hk : 0 < K) (δ : ℝ) {T i : ℕ}
    (h : (T,i) ∈ (Terminal.scaleCall G s t c K M δ).support) :
    0 < T ∧ T ≤ 8*K := by
  unfold Terminal.scaleCall at h
  obtain ⟨ω, hw⟩ := Terminal.probeCall_support _ _ _ _ _ _ _ _ h
  have he := congrArg Prod.fst hw
  dsimp only at he
  rw [← he]
  unfold Terminal.choose chosenScale
  constructor
  · positivity
  · calc
      _ ≤ 2 * 2 ^ Terminal.scaleCap K := by
        apply Nat.mul_le_mul_left
        apply Nat.pow_le_pow_right (by decide)
        exact Nat.le_of_lt_succ (crossing _).isLt
      _ ≤ 8*K := by have hc := (Terminal.caps K 1 hk (by decide)).2.1; omega

theorem Terminal.scaleCall_dyadic {V : Type} [Fintype V] (G : SimpleGraph V)
    (s t : V) (c : V → ℕ) {K M : ℕ} (δ : ℝ) {T i : ℕ}
    (h : (T,i) ∈ (Terminal.scaleCall G s t c K M δ).support) :
    ∃ k : ℕ, T = 2^k := by
  unfold Terminal.scaleCall at h
  obtain ⟨ω, hw⟩ := Terminal.probeCall_support _ _ _ _ _ _ _ _ h
  have he := congrArg Prod.fst hw
  dsimp only at he
  rw [← he]
  unfold Terminal.choose chosenScale
  exact ⟨_, (pow_succ' 2 _).symm⟩

def tapeWidth (a : ℕ) :=
  (12+4800000*(10+2*(a+7)))+(34+16000000*(a+8))

theorem tape_card {V : Type} [Fintype V] {G : SimpleGraph V} {s t : V}
    (p : G.Walk s t) (T a : ℕ)
    (ha : a+17 ≤ Nat.clog 2 (Fintype.card V)) :
    Fintype.card ((scheme p T a).CutTape × DirectionTape (Fintype.card V) a) ≤
      2^(tapeWidth a * Nat.clog 2 (Fintype.card V)) := by
  obtain ⟨d, hd, hc⟩ := Direction.tape_size (Fintype.card V) a (by omega)
  rw [Fintype.card_prod, word_card, hc, ← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have hb := scheme_bits p T a ha
  unfold tapeWidth
  nlinarith

end PathPrinting.Forest
