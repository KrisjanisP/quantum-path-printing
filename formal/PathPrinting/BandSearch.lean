module

public import PathPrinting.BandRatio
public import PathPrinting.BallSamples

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph GraphFlow Confidence Balls Paid

variable {V : Type} [Fintype V]

def searchHeight (P : Balls.Settings) (c : V → ℕ) (i : Fin (P.clocks+1))
    (D : SimpleGraph V) (K g : ℕ) (a b : V) : Paid ℕ := by
  classical
  exact (Paid.collect (K+1) (fun j => P.shared c (2^j.val) i D a b)).send fun z =>
    2^(2 + firstIndex K (fun j => decide ((1/2:ℝ) ≤
      if hj : j < K+1 then z ⟨j,hj⟩ else 0)) + g)

theorem Tuned.height {G D : SimpleGraph V} {x y a b : V} {c : V → ℕ}
    {L K g : ℕ} {P : Balls.Settings} {i : Fin (P.clocks+1)} {T R d γ : ℝ}
    (h : Tuned G x y c L P i T) (hd : D ≤ G)
    (ha : ClockReuse.Ball G x a L) (hb : ClockReuse.Ball G x b L)
    (hK : 2^K ≤ L) (he : 5*P.θ < 1/24) (hr : IsResistance D a b R)
    (hR : 2*max 1 R ≤ (2:ℝ)^K) (hdist : 1 ≤ d)
    (hg : γ = (1/2:ℝ)^g) (hl : γ*d ≤ R) (hu : R ≤ d) :
    Paid.Meets (searchHeight P c i D K g a b)
      (fun H => d ≤ (H:ℝ) ∧ (H:ℝ) ≤ 16*d/γ)
      (((K:ℝ)+1)*T) (((K:ℝ)+1)*P.η) := by
  classical
  unfold searchHeight
  have hn : (K:ℝ)+1 = ((K+1:ℕ):ℝ) := by push_cast; rfl
  rw [hn]
  apply (Paid.collect_meets (τ := T) h.precision.risk.le
    (fun j : Fin (K+1) => P.shared c (2^j.val) i D a b)
    (fun j => Accurate D a b (2^j.val) (5*P.θ)) ?_).send
  swap
  · intro j
    have hh : 1 ≤ 2^j.val := Nat.one_le_pow _ _ (by omega)
    have hlen : 2^j.val ≤ L :=
      (Nat.pow_le_pow_right (by omega) (by omega)).trans hK
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using h.read hd hh hlen ha hb
  · intro z hz
    let est : ℕ → ℝ := fun j => if hj : j < K+1 then z ⟨j,hj⟩ else 0
    let hit : ℕ → Bool := fun j => decide ((1/2:ℝ) ≤ est j)
    have hs := scale_reading hr K hit est hR he (by
      intro j hj
      have hjK : j < K+1 := by have := firstIndex_le K hit; omega
      simpa only [est, dite_eq_left hjK] using hz ⟨j,hjK⟩) (by
      intro j hj
      simp [hit])
    have hγ : 0 < γ := by rw [hg]; positivity
    have hm := main_scale hdist hγ hl hu hs.2.1 hs.2.2
    have hid : ((2^(2 + firstIndex K hit + g) : ℕ) : ℝ) =
        4 * firstSmall K hit / γ := by
      rw [hg]
      simp [firstSmall, Nat.cast_pow, pow_add, div_eq_mul_inv]
    change d ≤ ((2^(2 + firstIndex K hit + g) : ℕ) : ℝ) ∧
      ((2^(2 + firstIndex K hit + g) : ℕ) : ℝ) ≤ 16*d/γ
    rw [hid]
    exact hm

end PathPrinting.Electrical
