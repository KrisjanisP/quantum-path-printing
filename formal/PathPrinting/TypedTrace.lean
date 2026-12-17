module

public import PathPrinting.TypedLedger

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.DriverKit

variable {P : Inventory} {D : Observer P.price} {l : ℕ} {A E : Type}

/-- Run the typed queue and record the charge and tag of each request in order. -/
def record (k : DriverKit P D l) (tag : ∀ X μ w, P.Item X μ w → E) :
    QueueCode P A → Paid ((A × DriverMeter) × List (ℕ × E))
  | .stop a => Paid.ret ((a,0),[])
  | .reserve w t => (k.record tag t).map fun z => (z.1,w+z.2)
  | .ask μ w op f =>
      let t := k.run op
      t.2.bind fun x => (k.record tag (f x)).map fun z =>
        (((z.1.1.1,t.1+z.1.1.2),(w,tag _ μ w op)::z.1.2),w+z.2)

variable (k : DriverKit P D l) (tag : ∀ X μ w, P.Item X μ w → E)

theorem record_eval (t : QueueCode P A) :
    (k.record tag t).send Prod.fst = k.eval t := by
  induction t with
  | stop a => rw [record,eval,Paid.send,Paid.ret,PMF.pure_map]; rfl
  | reserve w t ih =>
    rw [record,eval,← ih]
    simp only [Paid.send,PMF.map_comp,Function.comp_def]
  | ask μ w op f ih =>
    simp only [record,eval,Paid.send,PMF.map_bind]
    congr 1
    funext x
    rw [← ih x]
    simp only [Paid.send,PMF.map_comp,Function.comp_def]

theorem record_bound (t : QueueCode P A) :
    ∀ z ∈ (k.record tag t).support, (z.1.2.map Prod.fst).sum ≤ z.2 := by
  induction t with
  | stop a =>
    intro z hz
    obtain rfl : z = (((a,0),[]),0) := by simpa [record,Paid.ret] using hz
    exact Nat.le_refl 0
  | reserve w t ih =>
    intro z hz
    obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    exact (ih y hy).trans (Nat.le_add_left _ _)
  | ask μ w op f ih =>
    intro z hz
    obtain ⟨x,_,hz⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
    obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    exact Nat.add_le_add_left (ih x y hy) w

theorem record_all (t : QueueCode P A) (good : ℕ → E → Prop)
    (h : ∀ {X μ w} (op : P.Item X μ w), good w (tag X μ w op)) :
    ∀ z ∈ (k.record tag t).support, ∀ e ∈ z.1.2, good e.1 e.2 := by
  induction t with
  | stop a =>
    intro z hz
    obtain rfl : z = (((a,0),[]),0) := by simpa [record,Paid.ret] using hz
    simp
  | reserve w t ih =>
    intro z hz
    obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    exact ih y hy
  | ask μ w op f ih =>
    intro z hz
    obtain ⟨x,_,hz⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
    obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact h op
    · exact ih x y hy e he

theorem record_meter (t : QueueCode P A) (charge : ℕ → E → DriverMeter)
    (h : ∀ {X μ w} (op : P.Item X μ w), (k.run op).1 = charge w (tag X μ w op)) :
    ∀ z ∈ (k.record tag t).support,
      z.1.1.2 = z.1.2.foldr (fun e u => charge e.1 e.2 + u) 0 := by
  induction t with
  | stop a =>
    intro z hz
    obtain rfl : z = (((a,0),[]),0) := by simpa [record,Paid.ret] using hz
    rfl
  | reserve w t ih =>
    intro z hz
    obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    exact ih y hy
  | ask μ w op f ih =>
    intro z hz
    obtain ⟨x,_,hz⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
    obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    simp only [List.foldr_cons]
    rw [h op, ih x y hy]

end PathPrinting.Electrical.DriverKit
