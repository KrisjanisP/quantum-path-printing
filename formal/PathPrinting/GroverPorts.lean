module

public import PathPrinting.GroverXor
public import PathPrinting.NeighborPad
public import PathPrinting.ListAdapter
public import PathPrinting.MatrixAdapter

@[expose] public section
noncomputable section
namespace PathPrinting.Grover.Router
open Physical Balls

variable {V A : Type} {u p n w : ℕ} {G : SimpleGraph V}

def listRoute (label : V ↪ Word u) (p : ℕ) (v : V) :
    Router V (Request V p) (2^p) (1+u) :=
  ⟨fun i => (v,i), fun _ y => unpack label y⟩

theorem list_answer (label : V ↪ Word u) (L : Lists G p) (v : V) :
    (listRoute label p v).answer (L.raw label) = L.neighbor v := by
  funext i
  exact unpack_flagged label _

def matrixRoute (label : V ↪ Fin (2^p)) (v : V) :
    Router V (V × V) (2^p) 1 :=
  ⟨fun i => (Adapter.bit label v).first (v,i),
    fun i y => ((Adapter.bit label v).decode (v,i) (y,fun j => j.elim0)).map Prod.fst⟩

theorem matrix_answer (label : V ↪ Fin (2^p)) (v : V) :
    (matrixRoute label v).answer (matrixRaw G) = (matrix G label).lists.neighbor v := by
  funext i
  exact congrArg (Option.map Prod.fst) ((Adapter.bit_supplies G label v) (v,i))

def twice (R : Router V A n w) (hn : 0 < n) : Router V A (2*n) w where
  addr i := if h : i.val < n then R.addr ⟨i.val,h⟩ else R.addr ⟨0,hn⟩
  decode i y := if h : i.val < n then R.decode ⟨i.val,h⟩ y else none

theorem twice_answer {c : V → ℕ} {B : Bank V c} {v : V}
    {R : Router V A (c v) w} {O : A → Word w}
    (hn : 0 < c v) (h : R.answer O = B v) :
    (R.twice hn).answer O = doubleBank B v := by
  funext i
  by_cases hi : i.val < c v
  · simpa [answer,twice,doubleBank,hi] using congrFun h ⟨i.val,hi⟩
  · simp [answer,twice,doubleBank,hi]

end PathPrinting.Grover.Router
