module

public import PathPrinting.ArborView
public import PathPrinting.ArborTags

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor
open SimpleGraph SeedWalk CutPlan Terminal

variable {V : Type} [Fintype V] (b : Setup V) {a : ℕ} (G : SimpleGraph V) (c : V → ℕ)

def gauge (T : ℕ) (z : Symbol V a) : Meter (shape b.s T a) (names V) (tags V a) :=
  ⟨seeds b.e z.1,b.f,c,seeds b.g z.2,1/(Fintype.card V:ℝ)^(a+128)⟩

def rootCheck (T : ℕ) (z : Symbol V a) : Paid Bool :=
  let n := Fintype.card V
  let J := clockCap n (2*n^2)
  let m := Terminal.trials (Fin 1) J (1/(n:ℝ)^(a+2))
  let H := G.deleteEdges ((shape b.s T a).cuts (seeds b.e z.1) 0 ∅)
  (probeCall (fun _ : Fin 1 => H) b.s b.t c (fun _ => T) J m
    (fun e => (fun i => passes (e i), ∑ i, powers m (e i)))).send (fun v => v 0)

def forward (u : Site V a) (x y : V) (U B : ℕ) :=
  let D := gauge b c u.T u.z
  let F := view b G u.T u.z u.A u.i
  (D.device u.i F u.x (fun _ => false)).forwardCall D.δ D.f D.τ x y U B

/-- Semantics at the measured-component interface. Even a disconnected
graph determines answers. No choice of a path is needed for this definition. -/
def respond : (j : Call V a) → Paid (Reply j)
  | .scale =>
      let n := Fintype.card V
      scaleCall G b.s b.t c n (2*n^2) (1/(n:ℝ)^a)
  | .draw => uniformCall (Symbol V a)
  | .root T z => rootCheck b G c T z
  | .edge u m x y =>
      (gauge b c u.T u.z).edge u.i (view b G u.T u.z u.A u.i) u.x (target b G u m) x y
  | .estimate u =>
      (gauge b c u.T u.z).estimate u.i (view b G u.T u.z u.A u.i) u.x
  | .read u v =>
      (gauge b c u.T u.z).read u.i (view b G u.T u.z u.A u.i) u.x v
  | .tag u x y U B => forward b G c u x y U B

variable {G} (p : G.Walk b.s b.t)

theorem root_eq (T : ℕ) (z : Symbol V a) :
    rootCheck b G c T z =
      let n := Fintype.card V
      (rootCall (scheme p T (a+3)) (fun _ : Fin 1 => seeds b.e z.1) c T n (2*n^2)
        (1/(n:ℝ)^(a+2))).send (fun v => v 0) := by
  rfl

theorem forward_eq (u : Site V a) (x y : V) (U B : ℕ)
    (h : ((scheme p u.T (a+3)).filterAt (seeds b.e u.z.1) u.A u.i).Adj x y) :
    forward b G c u x y U B =
      (loaded b p c u.T u.z).tag u.i
        ((scheme p u.T (a+3)).filterAt (seeds b.e u.z.1) u.A u.i) u.x x y U B := by
  unfold forward
  rw [view_eq b p]
  dsimp only
  rw [Search.forwardCall_eq _ _ _ _ h]
  rfl

end PathPrinting.Forest.Arbor
