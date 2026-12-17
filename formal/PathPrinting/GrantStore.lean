module

public import PathPrinting.ShotWindow

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Ten
open Paid Balls

abbrev Coupons (n : ℕ) := Fin 10 → Fin (128*size n+1)

/-- Store only the ten clock indices of the grant calibration. -/
def coupons (R : Rules) (g n : ℕ) {V : Type} [Fintype V] (G : SimpleGraph V)
    (c : V → ℕ) (x y : V) (z : (driver R g n).A.Setting) : Paid (Coupons n) :=
  Paid.collect 10 fun i =>
    (((driver R g n).P i).calibrate G c x y ((driver R g n).A.heightCap z.1)).send Prod.fst

def redeem (R : Rules) (g n : ℕ) (v : Coupons n) : ℕ :=
  deadline (driver R g n).N (driver R g n).B fun i =>
    Real.sqrt ((driver R g n).P i).θ * Calibration.clock (v i)

theorem redeem_eq (R : Rules) (g n : ℕ) {V : Type} [Fintype V] (G : SimpleGraph V)
    (c : V → ℕ) (x y : V) (z : (driver R g n).A.Setting) :
    (coupons R g n G c x y z).send (redeem R g n) = (driver R g n).issue G c x y z := by
  let C := driver R g n
  let p : Fin 10 → Paid (Fin (128*size n+1) × ℝ) :=
    fun i => (C.P i).calibrate G c x y (C.A.heightCap z.1)
  let f (i : Fin 10) (r : Fin (128*size n+1) × ℝ) :=
    Real.sqrt (C.P i).θ * Calibration.clock r.1
  change (collect 10 fun i => (p i).send Prod.fst).send (redeem R g n) =
    (collect 10 fun i => (p i).send (f i)).send (deadline C.N C.B)
  rw [← collect_send p (fun _ => Prod.fst), ← collect_send p f, send_send, send_send]
  rfl

theorem Public.coupons_builds {R : Rules} {g n : ℕ} {β α : ℝ} (h : Public R g n β α)
    {V : Type} [Fintype V] (G : SimpleGraph V) (c : V → ℕ) (x y : V)
    (z : (driver R g n).A.Setting) (hz : z.1 ≤ (driver R g n).A.b.K) :
    Builds (Fare G c (box R n)) (coupons R g n G c x y z) := by
  let C := driver R g n
  have hm : 10+C.A.b.K+C.A.P.exponent ≤ 5*(box R n).N :=
    (le_max_right _ _).trans h.shot_range
  have hq : 10+z.1+C.A.P.exponent ≤ 5*(box R n).N :=
    (Nat.add_le_add_right (Nat.add_le_add_left hz _) _).trans hm
  apply Builds.collect
  intro i
  exact (Fare.calibrate (P := C.P i) ⟨le_rfl,le_rfl⟩ G c x y hq).send Prod.fst

theorem Public.shot_grant {R : Rules} {g n : ℕ} {β α : ℝ} (h : Public R g n β α)
    {V : Type} [Fintype V] (G : SimpleGraph V) (c : V → ℕ) (x y : V)
    (z : (driver R g n).A.Setting) (hz : z.1 ≤ (driver R g n).A.b.K) :
    Builds (Fare G c (box R n)) ((driver R g n).issue G c x y z) := by
  rw [← redeem_eq]
  exact (h.coupons_builds G c x y z hz).send _

theorem coupons_card (n : ℕ) : Fintype.card (Coupons n) ≤ 2^(1280*size n) := by
  simp only [Coupons, Fintype.card_pi_const, Fintype.card_fin]
  calc
    (128*size n+1)^10 ≤ (2^(128*size n))^10 :=
      Nat.pow_le_pow_left Nat.lt_two_pow_self 10
    _ = 2^(1280*size n) := by rw [← pow_mul, Nat.mul_comm (128*size n) 10, ← Nat.mul_assoc]

end PathPrinting.Electrical.Ten
