module

public import PathPrinting.ArborHomeTurn
public import PathPrinting.ArborMetered

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor
open Physical

set_option autoImplicit false

theorem reset_wrappers_le {u p : ℕ} (x : Word (u+p)) (j : ℕ) :
    2*(Ingress.AddressReset.gates x).length*(j+1) ≤ 2*(u+p)*(4*j+2) := by
  have hg := Ingress.AddressReset.sweep_length_le x
  calc
    _ ≤ 2*(u+p)*(j+1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hg)
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

/-- Wrap every scheduled turn and the final read, even on an idle panel. -/
def Order.resetFee {n a D : ℕ} (x : Word (digits n+Nat.clog 2 D)) :
    {X : Type} → (o : Order n a X) → o.Ready → ℕ
  | _, .save _, _ | _, .flip, _ => 0
  | _, .walk J, h => 2*(Ingress.AddressReset.gates x).length*
      ((Ripple.total J.width J.stages (J.engine h).cost).turns+1)

theorem Order.resetFee_le {n a D r l : ℕ} {A T Z X : Type} {s : Fin n}
    {B : Adapter (Fin n) A (Nat.clog 2 D) r l}
    {P : Selector.Pinout (digits n) B} {C : Chip (naming n) B T Z}
    (L : Ingress.Leads P C) (W : Word (digits n+Nat.clog 2 D) → Word r)
    (m : Scratch (digits n)) (ha : a+22 ≤ digits n) (o : Order n a X) (h : o.Ready) :
    o.resetFee (Ingress.resetKey P s) h ≤
      2*(digits n+Nat.clog 2 D)*(o.reflectRead L W m s ha h).extra.2 := by
  cases o with
  | save | flip => exact Nat.zero_le _
  | walk J =>
    simp only [Order.resetFee,Order.reflectRead,Event.extra,Front.judged,Front.reserve]
    simpa only [Nat.mul_comm 4] using
      reset_wrappers_le (u := digits n) (p := Nat.clog 2 D) (Ingress.resetKey P s)
        (Ripple.total J.width J.stages (J.engine h).cost).turns

/-- Bound the wrapper work using the existing extra-local-operation column. -/
def Meter.resetCost {n : ℕ} (a D : ℕ) (Q : Tariff) (request : ℕ) (z : Meter n) : ℕ :=
  z.cost a Q request + Q.localOp*(2*(digits n+Nat.clog 2 D)*z.previous.report.journal.2.2.1.2)

theorem Meter.resetCost_le {n : ℕ} (z : Meter n) (a D : ℕ) (Q : Tariff) (request : ℕ) :
    z.resetCost a D Q request ≤ z.cost a (stretch (1+2*(digits n+Nat.clog 2 D)) Q) request := by
  have he :
      z.cost a (stretch (1+2*(digits n+Nat.clog 2 D)) Q) request =
        z.resetCost a D Q request +
          Q.localOp*(2*(digits n+Nat.clog 2 D))*(z.previous.report.journal.2.1.2+z.2.2) := by
    simp only [Meter.cost,Meter.resetCost,Receipt.cost,Report.cost,Book.total,stretch]
    ring
  rw [he]
  exact Nat.le_add_right _ _

theorem Meter.Pays.reset_bound {n a D l j : ℕ} {time : ℝ} {z : Meter n}
    (h : z.Pays a D l j time) (Q : Tariff) (request : ℕ) :
    let Q' := stretch (1+2*(digits n+Nat.clog 2 D)) Q
    (z.resetCost a D Q request : ℝ) ≤
      (multiplier (digits n) l (loading n D (stretch j Q'))
        (pencil (digits n)) (Meter.bump n Q' request) : ℝ)*time +
        startup (population n) a (Meter.bump n Q' request) := by
  dsimp only
  exact (Nat.cast_le.mpr (z.resetCost_le a D Q request)).trans (h.2 _ _)

end PathPrinting.Forest.Arbor
