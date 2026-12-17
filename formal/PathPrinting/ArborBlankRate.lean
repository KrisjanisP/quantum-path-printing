module

public import PathPrinting.ArborReflectFeed

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor
open Physical

variable {n a D K M : ℕ} {s t : Fin n} {ha : a+22 ≤ digits n}
  {X : Type}

def Order.blankFee : Order n a X → ℕ
  | .save _ | .flip => 0
  | .walk J => Halo.acceptanceCost J.width J.stages

def blankRate (n : ℕ) := 260*digits n+7

theorem Order.blank_le (ha : a+22 ≤ digits n) (o : Order n a X) (h : o.Ready) :
    o.blankFee ≤ blankRate n := by
  cases o with
  | save | flip => exact Nat.zero_le _
  | walk J =>
    obtain ⟨_,_,_,hb,hk⟩ := J.budget ha h
    rw [blankFee,Halo.acceptanceCost_eq,blankRate]
    omega

abbrev Meter (n : ℕ) := (Option Bool × List (Fin n)) × Columns × ℕ

def Meter.previous (z : Meter n) : Receipt n := (z.1,z.2.1)

def Meter.cost (a : ℕ) (Q : Tariff) (request : ℕ) (z : Meter n) :=
  z.previous.cost a Q request + Q.localOp*z.2.2

def Meter.bump (n : ℕ) (Q : Tariff) (request : ℕ) := request + Q.localOp*blankRate n

theorem Meter.cost_le (z : Meter n) (h : z.2.2 ≤ blankRate n * z.previous.report.2.2)
    (a : ℕ) (Q : Tariff) (request : ℕ) :
    z.cost a Q request ≤ z.previous.cost a Q (bump n Q request) := by
  have hr := Nat.mul_le_mul_left Q.localOp h
  rw [← Nat.mul_assoc] at hr
  simp only [cost,Receipt.cost,Report.cost,bump,Nat.add_mul,Nat.mul_add]
  omega

namespace Feed

variable (hne : s ≠ t) (R : Rig s t ha D) (d : Dirty s t ha D)
  (f : Feed s t ha D) (g : Normal f) (hk : K ≤ population n) (hm : M ≤ 2*(population n)^2)

/-- This final column counts both blank-register tests even on an idle
walk, where the reader has no script entries at all. -/
def meter : Paid (Meter n) :=
  R.console.replay (fun i => (f i).sample (g i))
    (fun i : Index s t ha D => (bill hne R d f i,(job i).blankFee)) (((((0,0,0,1),0),0),0),0)
    (streamFuel (population n)) none (allowance ha hk hm)

theorem meter_project :
    (meter hne R d f g hk hm).send Meter.previous = play hne R d f g hk hm := by
  unfold meter play
  exact R.console.project _ _ _ (AddMonoidHom.fst Columns ℕ) _ _ _

theorem meter_bound (y) (hy : y ∈ (meter hne R d f g hk hm).support) :
    y.1.2.2 ≤ blankRate n * y.1.previous.report.2.2 := by
  let P : Columns × ℕ → Prop := fun v => v.2 ≤ blankRate n * v.1.1.2
  have hop (i : Index s t ha D) (hi : opOK i) : P (bill hne R d f i,(job i).blankFee) := by
    change (job i).blankFee ≤ blankRate n * 1
    rw [Nat.mul_one]
    exact Order.blank_le ha _ (order_sound s t _ D ⊥ hne ha i hi).ready
  have add (u v : Columns × ℕ) (hu : P u) (hv : P v) : P (u+v) := by
    change u.2 + v.2 ≤ blankRate n * (u.1.1.2 + v.1.1.2)
    rw [Nat.mul_add]
    exact Nat.add_le_add hu hv
  rw [meter,R.console.replay_eq] at hy
  exact record_closed _ _ _ _ _ _ P (Nat.zero_le _) (Nat.zero_le _) add hop _ _ _ y hy

end Feed
end PathPrinting.Forest.Arbor
