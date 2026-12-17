module

public import PathPrinting.LocalMeter

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

theorem scheme_window {V : Type} [Fintype V] {G : SimpleGraph V} {s t : V}
    (p : G.Walk s t) (T a : ℕ) (hT : T ≤ 8*Fintype.card V)
    (hn : a+20 ≤ Nat.clog 2 (Fintype.card V)) :
    let n := Fintype.card V
    let u := Nat.clog 2 n
    let Q := scheme p T (a+3)
    Q.N ≤ 4*u ∧ Q.L ≤ u^2 ∧
      SeedWalk.trials (Direction.confidence n (a+3)) ≤ 10^8*u^2 ∧
      attempts n a ≤ u^2 ∧ Search.rounds V ≤ 14*u ∧
      Terminal.scaleCap n ≤ 2*u ∧ Terminal.clockCap n (2*n^2) ≤ 4*u ∧
      (∀ i, Nat.clog 2 (Q.H i) ≤ 20*u) := by
  let n := Fintype.card V
  let u := Nat.clog 2 n
  let Q := scheme p T (a+3)
  have hu : 20 ≤ u := by dsimp [u, n]; omega
  have hna : (a+3)+17 ≤ Nat.clog 2 n := by dsimp [n]; omega
  have hl := listSize_le n (a+3) hna
  have hp := log_power n (a+3) 0 hna (by omega)
  have hN : Q.N ≤ 4*u := hp.1
  have hL : Q.L ≤ u^2 := hl
  have htrial : SeedWalk.trials (Direction.confidence n (a+3)) ≤ 10^8*u^2 := by
    have h := hp.2.1
    change SeedWalk.trials (Direction.confidence n (a+3)) ≤ 4000001*Q.N^2 at h
    have hsq := Nat.pow_le_pow_left hN 2
    nlinarith
  have hattempt : attempts n a ≤ u^2 := by
    unfold attempts
    change (a+3)*u ≤ u^2
    nlinarith
  have hround : Search.rounds V ≤ 14*u := by
    have hlog := Nat.log_le_clog 2 n
    change Nat.log 2 n ≤ u at hlog
    unfold Search.rounds
    change 7*(Nat.log 2 n+1) ≤ 14*u
    omega
  have hnsize : n ≤ 2^u := Nat.le_pow_clog (by decide) n
  have hscale : Terminal.scaleCap n ≤ 2*u := by
    unfold Terminal.scaleCap
    apply Nat.clog_le_of_le_pow
    calc
      2*n ≤ 2*2^u := Nat.mul_le_mul_left _ hnsize
      _ = 2^(u+1) := by rw [pow_succ]; omega
      _ ≤ 2^(2*u) := Nat.pow_le_pow_right (by decide) (by omega)
  have hclock : Terminal.clockCap n (2*n^2) ≤ 4*u := by
    have hc : Nat.clog 2 (2048*n*(2*n^2)) ≤ 12+3*u := by
      apply Nat.clog_le_of_le_pow
      calc
        2048*n*(2*n^2) ≤ 4096*(2^u)^3 := by
          have hsq := Nat.pow_le_pow_left hnsize 2
          nlinarith
        _ = 2^(12+3*u) := by
          rw [pow_add, Nat.mul_comm 3 u, pow_mul]
          norm_num
    unfold Terminal.clockCap
    omega
  have hb : startLog n (a+3) T ≤ 4*u := by
    exact start_bound n T (listSize n (a+3)) (by omega) hT hl
  have hpow : 4*u ≤ 2^(u+2) := by
    have h : u ≤ 2^u := by
      induction u with
      | zero => simp
      | succ k ih =>
        rw [pow_succ]
        have : 0 < 2^k := by positivity
        omega
    rw [pow_add]
    norm_num
    omega
  have hH (i : ℕ) : Nat.clog 2 (Q.H i) ≤ 20*u := by
    apply Nat.clog_le_of_le_pow
    calc
      Q.H i ≤ (2^(u+2))^6 * 2^(4*u) := by
        apply Nat.mul_le_mul
        · exact Nat.pow_le_pow_left (hN.trans hpow) 6
        · change scale (startLog n (a+3) T) (baseLog n) i ≤ 2^(4*u)
          unfold scale
          exact Nat.pow_le_pow_right (by decide) (by omega)
      _ = 2^(6*(u+2)+4*u) := by
        rw [← pow_mul, ← pow_add, Nat.mul_comm (u+2) 6]
      _ ≤ 2^(20*u) := Nat.pow_le_pow_right (by decide) (by omega)
  exact ⟨hN,hL,htrial,hattempt,hround,hscale,hclock,hH⟩

end PathPrinting.Forest
