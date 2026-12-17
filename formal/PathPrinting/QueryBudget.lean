module

public import PathPrinting.Search

@[expose] public section
noncomputable section

namespace PathPrinting.Forest.Search

open scoped PathPrinting.GraphFlow BigOperators

variable {V : Type} [Fintype V] {G : SimpleGraph V} (Q : Search G)

theorem table_card : Fintype.card Q.Test =
    (Q.K+1)*(2 + (Fintype.card G.edgeSet + 1 + 2*(Q.b+2))*(Fintype.card V)^2) ∧
    Fintype.card Q.Row = (Q.K+1)*(Q.b+2)*(Fintype.card V)^2 := by
  simp [Test, Row, Clock, Scale, Schedule.Index, Fintype.card_prod, Fintype.card_sum]
  constructor <;> ring

theorem valid_of_total (hG : G.IsAcyclic) (hc : ∀ v, 1 ≤ Q.c v)
    (hp : ∀ v, ports G v ≤ Q.c v) (hd : DiameterAt G Q.root Q.H)
    (hk : 1024*Q.H*(∑ v, Q.c v) ≤ (Schedule.tick Q.K)^2) : Q.Valid := by
  classical
  refine ⟨hG, hc, hp, hd, ?_⟩
  have hv : Q.volume ≤ ∑ v, (Q.c v : ℝ) := by
    unfold volume OnePin.mass
    apply Finset.sum_le_sum
    intro v _
    simp only [Slots.cut, weight]
    split <;> simp
  have hk' : (1024 : ℝ) * Q.H * (∑ v, (Q.c v : ℝ)) ≤ (Schedule.tick Q.K : ℝ)^2 := by
    exact_mod_cast hk
  rw [← Schedule.tick_cast]
  exact (mul_le_mul_of_nonneg_left hv (by positivity)).trans hk'

theorem valid_of_mass (hG : G.IsAcyclic) (hc : ∀ v, 1 ≤ Q.c v)
    (hp : ∀ v, ports G v ≤ Q.c v)
    (hw : ∑ v, Q.c v ≤ 2*(Fintype.card V)^2)
    (hd : DiameterAt G Q.root Q.H)
    (hk : 5 + Q.b + Nat.clog 2 (Fintype.card V) ≤ Q.K) : Q.Valid := by
  classical
  apply Q.valid_of_total hG hc hp hd
  have hpow : Fintype.card V ≤ 2 ^ Nat.clog 2 (Fintype.card V) := Nat.le_pow_clog (by decide) _
  have htick : 64 * Q.H * Fintype.card V ≤ Schedule.tick Q.K := by
    calc
      64 * Q.H * Fintype.card V ≤ 64 * Q.H * 2 ^ Nat.clog 2 (Fintype.card V) := by gcongr
      _ = 2 ^ (6 + Q.b + Nat.clog 2 (Fintype.card V)) := by simp [H, pow_add]
      _ ≤ Schedule.tick Q.K := by
        unfold Schedule.tick
        exact Nat.pow_le_pow_right (by decide) (by omega)
  have hh : 1 ≤ Q.H := Q.H_pos
  calc
    1024 * Q.H * (∑ v, Q.c v) ≤ 1024 * Q.H * (2*(Fintype.card V)^2) := by gcongr
    _ ≤ (64 * Fintype.card V)^2 * Q.H := by nlinarith
    _ ≤ (64 * Fintype.card V)^2 * Q.H^2 := by
      gcongr
      nlinarith
    _ = (64 * Q.H * Fintype.card V)^2 := by ring
    _ ≤ (Schedule.tick Q.K)^2 := Nat.pow_le_pow_left htick _

theorem valid_of_size (hG : G.IsAcyclic) (hc : ∀ v, 1 ≤ Q.c v)
    (hp : ∀ v, ports G v ≤ Q.c v) (hn : ∀ v, Q.c v ≤ Fintype.card V)
    (hd : DiameterAt G Q.root Q.H)
    (hk : 5 + Q.b + Nat.clog 2 (Fintype.card V) ≤ Q.K) : Q.Valid := by
  classical
  apply Q.valid_of_mass hG hc hp ?_ hd hk
  have hs : (∑ v, Q.c v) ≤ (Fintype.card V)^2 := by
    calc
      (∑ v, Q.c v) ≤ ∑ _v : V, Fintype.card V := Finset.sum_le_sum (fun v _ => hn v)
      _ = (Fintype.card V)^2 := by simp [pow_two]
  omega

end PathPrinting.Forest.Search
