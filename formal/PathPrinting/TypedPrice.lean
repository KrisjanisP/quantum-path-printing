module

public import PathPrinting.TypedLedger
public import PathPrinting.TypedRun

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Spool
open Paid

abbrev RawOutput (V : Type) := Option Bool × List V
abbrev RawLog (V : Type) := Paid ((RawOutput V × ℕ) × DriverMeter)

variable {V : Type}

def Account (l : ℕ) (R : Rules) (n cap : ℕ) (p : RawLog V) :=
  ∀ z ∈ p.support, DriverMeter.Valid l z.1.2 ∧ z.1.2.turns+z.1.2.units ≤ z.2 ∧
    z.2 ≤ cap ∧ z.1.1.2 ≤ startup R n + perEvent R n * (4*z.2+1)

def amount (z : (RawOutput V × ℕ) × DriverMeter) :=
  z.1.2 + z.2.flips + z.2.raw + z.2.perms

def spent (p : RawLog V) : Paid (RawOutput V) :=
  p.map fun z => (z.1.1.1,amount z.1)

def fee (l : ℕ) := 18*(l+1)+4

def hardPrice (l : ℕ) (R : Rules) (n t : ℕ) :=
  startup R n + perEvent R n + (4*perEvent R n+fee l)*t

def paidPrice (l : ℕ) (R : Rules) (n : ℕ) (T : ℝ) :=
  (startup R n : ℝ) + perEvent R n + (4*(perEvent R n : ℝ)+fee l)*T

namespace Account

variable {l n cap : ℕ} {R : Rules} {p : RawLog V}

theorem meter_cost {u : DriverMeter} (h : DriverMeter.Valid l u) :
    u.flips + u.raw + u.perms ≤ fee l * (u.turns+u.units) := by
  obtain ⟨hs,hr,hp⟩ := h
  have hf : 1 ≤ fee l := by unfold fee; omega
  have hflip : u.flips ≤ fee l * u.flips := by simpa using Nat.mul_le_mul_right u.flips hf
  let w := u.turns + u.checks
  have hm : u.turns ≤ w := Nat.le_add_right _ _
  have hn : u.scans+u.checks ≤ w := Nat.add_le_add_right hs _
  calc
    u.flips + u.raw + u.perms ≤ fee l * u.flips +
         (w*(4*(l+1))+w*(2*(l+1))) +
         (w*(8*(l+1)+3)+w*(4*(l+1)+1)) := by
      rw [hr,hp]
      exact Nat.add_le_add
        (Nat.add_le_add hflip
          (Nat.add_le_add (Nat.mul_le_mul_right _ hm) (Nat.mul_le_mul_right _ hn)))
        (Nat.add_le_add (Nat.mul_le_mul_right _ hm) (Nat.mul_le_mul_right _ hn))
    _ = fee l * (u.turns+u.units) := by unfold w DriverMeter.units fee; ring

theorem cost (h : Account l R n cap p) :
    ∀ z ∈ p.support, amount z.1 ≤ hardPrice l R n z.2 := by
  intro z hz
  obtain ⟨hv,ht,_,hb⟩ := h z hz
  calc
    amount z.1 ≤ startup R n + perEvent R n * (4*z.2+1) + fee l * z.2 := by
      rw [amount,add_assoc _ _ z.1.2.raw,add_assoc]
      exact Nat.add_le_add hb ((meter_cost hv).trans (Nat.mul_le_mul_left _ ht))
    _ = hardPrice l R n z.2 := by unfold hardPrice; ring

theorem hard (h : Account l R n cap p) : Bound (spent p) (hardPrice l R n cap) := by
  intro z hz
  obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
  exact (h.cost y hy).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (h y hy).2.2.1) _)

theorem actual (h : Account l R n cap p) {T : ℝ} :
    ∀ z ∈ p.support, (z.2:ℝ) ≤ T → (amount z.1:ℝ) ≤ paidPrice l R n T := by
  intro z hz ht
  have hc : (amount z.1 : ℝ) ≤ (hardPrice l R n z.2 : ℝ) := by exact_mod_cast h.cost z hz
  have hn : 0 ≤ 4*(perEvent R n : ℝ)+(fee l : ℝ) := by positivity
  refine hc.trans ?_
  simp only [hardPrice,paidPrice,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  exact add_le_add_right (mul_le_mul_of_nonneg_left ht hn) _

theorem success (h : Account l R n cap p) {P : RawOutput V → Prop} {T δ : ℝ}
    (hs : Meets p (fun y => P y.1.1) T δ) :
    Meets (spent p) P (paidPrice l R n T) δ := by
  unfold Meets spent Confidence.miss
  rw [PMF.toOuterMeasure_map_apply]
  refine le_trans (Confidence.miss_support ?_) hs
  intro z hz hok
  exact ⟨hok.1,h.actual z hz hok.2⟩

theorem calls (h : Account l R n cap p) :
    ∀ z ∈ p.support, z.1.2.raw ≤ 6*(l+1)*z.2 := by
  intro z hz
  obtain ⟨⟨hs,hr,_⟩,ht,_,_⟩ := h z hz
  unfold DriverMeter.units at ht
  have hturn : z.1.2.turns ≤ z.2 := by omega
  have hscan : z.1.2.scans+z.1.2.checks ≤ z.2 := by omega
  calc
    z.1.2.raw ≤ z.2*(4*(l+1))+z.2*(2*(l+1)) := by
      rw [hr]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ hturn) (Nat.mul_le_mul_right _ hscan)
    _ = 6*(l+1)*z.2 := by ring

end Account
end PathPrinting.Electrical.Spool
