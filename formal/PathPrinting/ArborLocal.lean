module

public import PathPrinting.ArborDial
public import PathPrinting.ArborScan

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor
open SimpleGraph SeedWalk CutPlan

variable {V : Type} [Fintype V] (b : Setup V) {a : ℕ} (T : ℕ) (z : Symbol V a)
    (s : Frames V a) (A : Dates V a) (x y : V)

def exit : Script V a (Option (V × V)) :=
  if s.isEmpty then .stop none else
    match saved s with
    | none => ask (.edge ⟨T,z,A,0,x⟩ (.escape s.length) x b.t)
    | some (j,k) =>
      let u := Site.mk T z A j x
      (ask (.read u k)).bind fun r =>
        match b.decode r with
        | none => .stop none
        | some v => ask (.edge u (.escape s.length) x v)

def tally : Script V a (Dates V a × ℕ) :=
  let u := Site.mk T z A s.length x
  prepare (shape b.s T a) x y s.length A
    (fun j v w => ask (.edge u (.one j) v w))
    (fun m v w => ask (.edge u (.batch m) v w))

def cross : Script V a (Option (V × V)) :=
  let m := (shape b.s T a).marked A (s.length+1)
  ask (.edge ⟨T,z,A,s.length,x⟩ (.batch m) x y)

variable {G : SimpleGraph V} (c : V → ℕ) (p : G.Walk b.s b.t)

theorem edge_eq (u : Site V a) (m : Mark (rows V a)) :
    Dialogue.serve (q := alphabet V a) (A := Option (V × V))
      (respond b G c) (ask (.edge u m x y)) =
    (loaded b p c u.T u.z).edge u.i
      ((scheme p u.T (a+3)).filterAt (seeds b.e u.z.1) u.A u.i) u.x (target b G u m) x y := by
  refine (serve_ask (respond b G c) (.edge u m x y)).trans ?_
  simp only [respond,view_eq b p]
  rfl

theorem read_eq (u : Site V a) (v : Label V a) :
    Dialogue.serve (q := alphabet V a) (A := Option ℕ)
      (respond b G c) (ask (.read u v)) =
    (loaded b p c u.T u.z).read u.i
      ((scheme p u.T (a+3)).filterAt (seeds b.e u.z.1) u.A u.i) u.x v := by
  refine (serve_ask (respond b G c) (.read u v)).trans ?_
  simp only [respond,view_eq b p]
  rfl

theorem exit_eq :
    (exit b T z s A x).serve (respond b G c) =
      (loaded b p c T z).boundary s A x := by
  unfold exit Meter.boundary
  by_cases hs : s.isEmpty
  · simp only [hs,↓reduceIte,Dialogue.serve]
  rw [ite_eq_right hs,ite_eq_right hs]
  cases saved s with
  | none =>
    simp only [edge_eq b _ _ c p,target,view_eq b p]
    rfl
  | some v =>
    rcases v with ⟨j,k⟩
    simp only [Dialogue.serve_bind,read_eq b c p]
    refine Paid.seq_congr _ ?_
    intro r _ _
    rw [b.correct]
    change (match unrank b.f r with
      | none => (Dialogue.stop none : Script V a (Option (V × V)))
      | some v => ask (.edge ⟨T,z,A,j,x⟩ (.escape s.length) x v)).serve (respond b G c) =
      match unrank b.f r with
      | none => Paid.ret none
      | some v => (loaded b p c T z).edge j
        ((scheme p T (a+3)).filterAt (seeds b.e z.1) A j) x
        (outside ((scheme p T (a+3)).filterAt (seeds b.e z.1) A s.length)) x v
    cases unrank b.f r with
    | none => rfl
    | some v =>
      simp only [edge_eq b _ _ c p,target,view_eq b p]

theorem tally_eq :
    (tally b T z s A x y).serve (respond b G c) =
      (loaded b p c T z).prepare s A x y := by
  erw [tally,serve_prepare]
  simp only [edge_eq b _ _ c p,target]
  rfl

theorem cross_eq :
    (cross b T z s A x y).serve (respond b G c) =
      (loaded b p c T z).cross s A x y := by
  simp only [cross,edge_eq b _ _ c p,target]
  rfl

end PathPrinting.Forest.Arbor
