module

public import PathPrinting.TableWidths
public import PathPrinting.TableWriter
public import PathPrinting.TableBudget

@[expose] public section
noncomputable section
namespace PathPrinting.Balls.Table

def workWidth (A R m u : ℕ) := deskWidth R m u + (width A R m u + 1)

set_option synthInstance.maxSize 4096 in
theorem work_card {V : Type} [Fintype V] {u : ℕ}
    (hv : Fintype.card V ≤ 2^u) (A R m : ℕ) :
    Fintype.card (Work V A R m) ≤ 2^workWidth A R m u := by
  have ho : Fintype.card (Option (Register V A R m)) ≤ 2^(width A R m u + 1) := by
    rw [Fintype.card_option, pow_add]
    simp only [pow_one]
    have hr := register_card hv A R m
    have hp : 1 ≤ 2^width A R m u := Nat.one_le_pow _ _ (by decide)
    omega
  rw [workWidth, pow_add]
  simpa [Work, Fintype.card_prod] using Nat.mul_le_mul (desk_card hv R m) ho

theorem work_square {m D u : ℕ} (A R : ℕ) (hu : 1 ≤ u) (hm : m ≤ D*u) :
    workWidth A R m u ≤ workWidth A R D 1 * u^2 := by
  have h1 : 1 ≤ u^2 := by nlinarith
  have hu2 : u ≤ u^2 := by nlinarith
  have he : entryWidth R m u ≤ entryWidth R D 1 * u := by
    unfold entryWidth
    nlinarith
  have hp : panelWidth A R m u ≤ panelWidth A R D 1 * u := by
    unfold panelWidth
    have hx : entryWidth R m u + 1 ≤ (entryWidth R D 1 + 1) * u := by
      nlinarith
    calc
      A * A * (entryWidth R m u + 1) ≤ A * A * ((entryWidth R D 1 + 1) * u) :=
        Nat.mul_le_mul_left _ hx
      _ = A * A * (entryWidth R D 1 + 1) * u := by ring
  have hs : savedWidth A R m u ≤ savedWidth A R D 1 * u := by
    unfold savedWidth
    nlinarith
  have hd1 : R + m + 2 ≤ (R + D + 2) * u := by nlinarith
  have hd2 : u + (m + (u + u)) + 2 ≤ (1 + (D + (1 + 1)) + 2) * u := by
    nlinarith
  have hd : deskWidth R m u ≤ deskWidth R D 1 * u^2 := by
    unfold deskWidth
    calc
      (R + m + 2) * (u + (m + (u + u)) + 2) ≤
          ((R + D + 2) * u) * ((1 + (D + (1 + 1)) + 2) * u) :=
        Nat.mul_le_mul hd1 hd2
      _ = (R + D + 2) * (1 + (D + (1 + 1)) + 2) * u^2 := by ring
  have hmprod : m * (savedWidth A R m u + 1) ≤
      D * (savedWidth A R D 1 + 1) * u^2 := by
    have hx : savedWidth A R m u + 1 ≤ (savedWidth A R D 1 + 1) * u := by
      nlinarith
    calc
      m * (savedWidth A R m u + 1) ≤ (D * u) * ((savedWidth A R D 1 + 1) * u) :=
        Nat.mul_le_mul hm hx
      _ = D * (savedWidth A R D 1 + 1) * u^2 := by ring
  have hw : width A R m u ≤ width A R D 1 * u^2 := by
    unfold width
    nlinarith [Nat.mul_le_mul_left (width A R D 1) hu2]
  unfold workWidth
  nlinarith

end PathPrinting.Balls.Table
