module

public import PathPrinting.GroverGate
public import PathPrinting.GroverPorts

@[expose] public section
noncomputable section
namespace PathPrinting.Balls
open Physical Grover

/-- Every vertex uses the same answer oracle, including the padded slots. -/
abbrev Routes (V U : Type) (c : V → ℕ) (w : ℕ) :=
  (v : V) → Router V U (c v) w

namespace Routes
variable {V U : Type} {c : V → ℕ} {u w p : ℕ} {G : SimpleGraph V}
  {B : Bank V c} {R : Routes V U c w} {O : U → Word w}

def Supplies (R : Routes V U c w) (O : U → Word w) (B : Bank V c) :=
  ∀ v, (R v).answer O = B v

def double (R : Routes V U c w) (hc : ∀ v, 0 < c v) : Routes V U (padded c) w :=
  fun v => (R v).twice (hc v)

theorem Supplies.double (h : Supplies R O B) (hc : ∀ v, 0 < c v) :
    Supplies (Routes.double R hc) O (doubleBank B) :=
  fun v => Router.twice_answer (hc v) (h v)

theorem Supplies.issue (h : Supplies R O B) (v : V) (r : ℕ) (f : V → Bool) (m : ℕ) :
    ((R v).issue O r f m).send Prod.fst = (locate B r v f).timeout m :=
  Router.issue_eq (h v) r f m

def listWires (label : V ↪ Word u) (p : ℕ) :
    Routes V (Request V p) (padded (fun _ => 2^p)) (1+u) :=
  double (c := fun _ => 2^p) (Router.listRoute label p) (fun _ => by positivity)

theorem list_supplies (label : V ↪ Word u) (L : Lists G p) :
    Supplies (listWires label p) (L.raw label) (doubleBank L.neighbor) :=
  Supplies.double (R := Router.listRoute label p) (Router.list_answer label L)
    (fun _ => by positivity)

def matrixWires (label : V ↪ Fin (2^p)) :
    Routes V (V × V) (padded (fun _ => 2^p)) 1 :=
  double (c := fun _ => 2^p) (Router.matrixRoute label) (fun _ => by positivity)

theorem matrix_supplies (G : SimpleGraph V) (label : V ↪ Fin (2^p)) :
    Supplies (matrixWires label) (matrixRaw G) (doubleBank (matrix G label).lists.neighbor) :=
  Supplies.double (R := Router.matrixRoute label) (Router.matrix_answer label)
    (fun _ => by positivity)

end Routes
end PathPrinting.Balls
