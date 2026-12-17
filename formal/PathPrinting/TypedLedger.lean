module

public import PathPrinting.TypedMeter

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
namespace DriverKit

variable {P : Inventory} {D : Observer P.price} {l : ℕ} {A : Type}

/-- Run the typed queue without disclosing the meter to its continuation. -/
def eval (k : DriverKit P D l) : QueueCode P A → Paid (A × DriverMeter)
  | .stop a => Paid.ret (a,0)
  | .reserve w t => (k.eval t).map fun z => (z.1,w+z.2)
  | .ask _ w op f =>
      let t := k.run op
      t.2.bind fun x => (k.eval (f x)).map fun z => ((z.1.1,t.1+z.1.2),w+z.2)

theorem project (k : DriverKit P D l) (t : QueueCode P A) :
    (k.eval t).map (fun z => ((z.1.1,z.1.2.turns,z.1.2.units),z.2)) = D.watch t.erase := by
  induction t with
  | stop a => rw [eval,QueueCode.erase,Observer.watch,Paid.ret,PMF.pure_map]; rfl
  | reserve w t ih =>
    simp only [eval,QueueCode.erase,Observer.watch,← ih,PMF.map_comp,
      Function.comp_def,Observer.add,Nat.zero_add]
  | ask p w op f ih =>
    rw [eval,QueueCode.erase,Observer.watch,PMF.map_bind,← k.exact_read op,PMF.bind_map]
    congr 1
    funext x
    simp only [← ih x,PMF.map_comp,Function.comp_def,Observer.add,DriverMeter.units_add]
    rfl

theorem sound (k : DriverKit P D l) (t : QueueCode P A) :
    ∀ z ∈ (k.eval t).support, DriverMeter.Valid l z.1.2 := by
  induction t with
  | stop a =>
    intro z hz
    obtain rfl : z = ((a,0),0) := by simpa [eval,Paid.ret] using hz
    exact DriverMeter.valid_zero l
  | reserve w t ih =>
    intro z hz
    obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    exact ih y hy
  | ask p w op f ih =>
    intro z hz
    obtain ⟨x,_,hz⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
    obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    exact DriverMeter.valid_add (k.valid op) (ih x y hy)

end DriverKit
end PathPrinting.Electrical
