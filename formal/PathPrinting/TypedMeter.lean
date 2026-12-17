module

public import PathPrinting.TypedTree
public import PathPrinting.SharedRoot

@[expose] public section
namespace PathPrinting.Electrical

/-- Additive measurements recorded by the electrical driver. -/
structure DriverMeter where
  turns : ℕ
  flips : ℕ
  scans : ℕ
  raw : ℕ
  perms : ℕ
  checks : ℕ

namespace DriverMeter

instance : Zero DriverMeter where
  zero := ⟨0,0,0,0,0,0⟩

instance : Add DriverMeter where
  add u v := ⟨u.turns+v.turns,u.flips+v.flips,u.scans+v.scans,u.raw+v.raw,
    u.perms+v.perms,u.checks+v.checks⟩

def units (u : DriverMeter) := u.flips + u.checks

theorem units_add (u v : DriverMeter) : (u+v).units = u.units + v.units := by
  change u.flips+v.flips+(u.checks+v.checks) = u.flips+u.checks+(v.flips+v.checks)
  omega

def Valid (l : ℕ) (u : DriverMeter) : Prop :=
  u.scans ≤ u.turns ∧
    u.raw = u.turns*(4*(l+1))+(u.scans+u.checks)*(2*(l+1)) ∧
    u.perms = u.turns*(8*(l+1)+3)+(u.scans+u.checks)*(4*(l+1)+1)

theorem valid_zero (l : ℕ) : Valid l 0 := by
  change Valid l ⟨0,0,0,0,0,0⟩
  simp [Valid]

theorem valid_add {l : ℕ} {u v : DriverMeter} (hu : Valid l u) (hv : Valid l v) :
    Valid l (u+v) := by
  obtain ⟨hus,hur,hup⟩ := hu
  obtain ⟨hvs,hvr,hvp⟩ := hv
  change Valid l ⟨u.turns+v.turns,u.flips+v.flips,u.scans+v.scans,u.raw+v.raw,
    u.perms+v.perms,u.checks+v.checks⟩
  refine ⟨Nat.add_le_add hus hvs,?_,?_⟩
  · simp only [hur,hvr,Nat.add_mul]
    ac_rfl
  · simp only [hup,hvp,Nat.add_mul]
    ac_rfl

end DriverMeter

/-- A typed operation returns its reply law and fixed measurements. -/
structure DriverKit (P : Inventory) (D : Observer P.price) (l : ℕ) where
  run : ∀ {X μ w}, P.Item X μ w → DriverMeter × PMF X
  exact_read : ∀ {X μ w} (op : P.Item X μ w),
    (run op).2.map (fun x => (x,(run op).1.turns,(run op).1.units)) = D.read (P.ok op)
  valid : ∀ {X μ w} (op : P.Item X μ w), DriverMeter.Valid l (run op).1

end PathPrinting.Electrical
