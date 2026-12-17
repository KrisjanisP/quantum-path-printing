module

public import PathPrinting.SharedLog

@[expose] public section
noncomputable section
namespace PathPrinting.Observer

variable {P : Pricing} {A B : Type} (D : Observer P)

private theorem map_compose (p : Log A) (f : A → Log B) (c : ℕ × ℕ) (w : ℕ) :
    (p.bind fun z => (f z.1.1).map (add z.1.2 z.2)).map (add c w) =
      (p.map (add c w)).bind fun z => (f z.1.1).map (add z.1.2 z.2) := by
  rw [PMF.map_bind, PMF.bind_map]
  congr 1
  funext z
  rw [PMF.map_comp]
  congr 1
  funext x
  simp only [Function.comp_apply, add]
  simp only [Nat.add_assoc]

theorem watch_follow (r : Recipe P A) (f : A → Recipe P B) :
    D.watch (r.follow f) =
      (D.watch r).bind fun z => (D.watch (f z.1.1)).map (add z.1.2 z.2) := by
  induction r with
  | stop a =>
    simp only [Recipe.follow, watch, Paid.ret, PMF.pure_bind]
    have h : (add (A := B) (0,0) 0) = id := by
      funext ⟨⟨b,c₁,c₂⟩,v⟩
      simp [add]
    rw [h, PMF.map_id]
  | reserve w t ih =>
    simp only [Recipe.follow, watch, ih]
    exact map_compose (D.watch t) (fun a => D.watch (f a)) (0,0) w
  | ask p w ok k ih =>
    simp only [Recipe.follow, watch, ih, PMF.bind_bind]
    congr 1
    funext z
    exact map_compose (D.watch (k z.1)) (fun a => D.watch (f a)) z.2 w

theorem watch_send (r : Recipe P A) (f : A → B) :
    D.watch (r.follow fun a => .stop (f a)) =
      (D.watch r).map fun z => ((f z.1.1,z.1.2),z.2) := by
  rw [D.watch_follow]
  simp only [watch, Paid.ret, PMF.pure_map, add, Nat.add_zero]
  change (D.watch r).bind (PMF.pure ∘ fun z => ((f z.1.1,z.1.2),z.2)) = _
  exact PMF.bind_pure_comp _ _

end PathPrinting.Observer
