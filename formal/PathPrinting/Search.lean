module

public import PathPrinting.Capacity
public import PathPrinting.ComponentTest
public import PathPrinting.Doubling
public import PathPrinting.FilterClock
public import PathPrinting.NameOrder
public import PathPrinting.Select

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

open SimpleGraph Slots Schedule
open scoped PathPrinting.GraphFlow

variable {V : Type} [Fintype V] {G : SimpleGraph V}

/-- Data for a single component query. The height bound is 2^b and the
last calibration clock is tick K. No path or scale is supplied. -/
structure Search (G : SimpleGraph V) where
  root : V
  c : V → ℕ
  b : ℕ
  K : ℕ
  P : Sym2 V → Bool

namespace Search
variable (Q : Search G)

def H := 2^Q.b
def weight (v : V) : ℝ := Q.c v
def volume := OnePin.mass (cut G Q.root Q.weight)

structure Valid : Prop where
  acyclic : G.IsAcyclic
  positive : ∀ v, 1 ≤ Q.c v
  enough : ∀ v, ports G v ≤ Q.c v
  diameter : DiameterAt G Q.root Q.H
  cap : 1024 * Q.H * Q.volume ≤ (Calibration.clock Q.K)^2

omit [Fintype V] in
lemma H_pos : 1 ≤ Q.H := one_le_pow₀ (by decide)

omit [Fintype V] in
lemma weight_nonneg (v : V) : 0 ≤ Q.weight v := Nat.cast_nonneg _

lemma volume_ge (hQ : Q.Valid) : 1 ≤ Q.volume := by
  classical
  have hl : (1:ℝ) ≤ cut G Q.root Q.weight Q.root := by
    simpa [cut, weight] using (show (1:ℝ) ≤ Q.c Q.root by exact_mod_cast hQ.positive _)
  exact hl.trans (Finset.single_le_sum (fun v _ => cut_nonneg G Q.root Q.weight
    Q.weight_nonneg v) (Finset.mem_univ _))

/-- The convention is fixed on unordered vertex pairs before choosing
the graph. Deleting other edges cannot change either endpoint. -/
def net (F : SimpleGraph V) : Flow.Net V F.edgeSet :=
  ⟨fun e => (namedEnds e.val).1,fun e => (namedEnds e.val).2⟩

omit [Fintype V] in
lemma net_ok (F : SimpleGraph V) : GraphFlow.IsOrientation F (net F) :=
  fun e => namedEnds_spec e.val

omit [Fintype V] in
theorem net_coherent {D : SimpleGraph V} (e : G.edgeSet) (f : D.edgeSet)
    (he : e.val = f.val) :
    ((net G).tail e,(net G).head e) = ((net D).tail f,(net D).head f) :=
  congrArg namedEnds he

theorem net_numbered {n : ℕ} (D : SimpleGraph (Fin n)) (e : D.edgeSet) :
    ((net D).tail e,(net D).head e) = sortedEnds e.val := namedEnds_sorted _

def one (F : SimpleGraph V) (x : V) :=
  Layout.layout (net F) (fun _ : Unit => x) Q.c Q.H

def two (x y : V) (h : ℕ) :=
  Layout.layout (net G) (fun u : Bool => if u then x else y) Q.c h

lemma one_valid (hQ : Q.Valid) (F : SimpleGraph V) (hF : F ≤ G) (x : V) :
    (Q.one F x).Valid Q.weight Q.H :=
  Layout.layout_valid _ _ _ _
    (fun v => (inc_le_ports hF _ (net_ok F) v).trans (hQ.enough v))
    (Layout.pinCount_le_of_injective _ _ _ (Function.injective_of_subsingleton _)
      hQ.positive Q.H_pos)

lemma two_valid (hQ : Q.Valid) (x y : V) (h : ℕ) (hne : x ≠ y) (hh : 1 ≤ h) :
    (Q.two x y h).Valid Q.weight h := by
  have hinj : Function.Injective (fun u : Bool => if u then x else y) := by
    intro a b
    cases a <;> cases b <;> simp [hne,hne.symm]
  exact Layout.layout_valid _ _ _ _
    (fun v => (inc_le_ports le_rfl _ (net_ok G) v).trans (hQ.enough v))
    (Layout.pinCount_le_of_injective _ _ _ hinj hQ.positive hh)

/-- `none` removes the qualifying edges; `some e` tests one sampled edge. -/
def remove (e : Option G.edgeSet) : SimpleGraph V :=
  G.deleteEdges (match e with | none => {f | Q.P f = true} | some f => {f.val})

abbrev Clock := Fin (Q.K+1)
abbrev Scale := Fin (Q.b+1+1)
abbrev Row := Q.Clock × Q.Scale × V × V
abbrev Test := Index Q.K ⊕ Q.Clock ×
  ((Option G.edgeSet × V × V) ⊕ Q.Scale × Bool × V × V)
abbrev Estimates := Q.Test → ℝ
abbrev Draws := Q.Row → ℕ → Option G.edgeSet

def size (j : Q.Scale) (extra : Bool) : ℕ :=
  if extra then 4*2^j.val else 2^j.val

omit [Fintype V] in
lemma size_bounds (j : Q.Scale) (extra : Bool) :
    1 ≤ Q.size j extra ∧ Q.size j extra ≤ 16*Q.H := by
  have hb : (2:ℕ)^j.val ≤ 2^(Q.b+1) :=
    Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ j.isLt)
  have hp : 0 < (2:ℕ)^j.val := by positivity
  rw [pow_succ] at hb
  unfold size H
  split <;> omega

def present (est : Q.Estimates) (i : Q.Clock) (e : Option G.edgeSet) (x y : V) :=
  decide (1/8 < est (.inr (i,.inl (e,x,y))))

def hit (est : Q.Estimates) (i : Q.Clock) (x y : V) := !Q.present est i none x y

def signal (est : Q.Estimates) (i : Q.Clock) (j : Q.Scale) (extra : Bool) (x y : V) : ℝ := by
  classical
  exact if x = y then 1 else est (.inr (i,.inr (j,extra,x,y)))

def scaleAt (est : Q.Estimates) (i : Q.Clock) (a b : V) :=
  crossing (fun j => Q.signal est i j false a b)

def lengthAt (est : Q.Estimates) (i : Q.Clock) (j : Q.Scale) (x y : V) :=
  4*(2:ℝ)^j.val * (1 / min 1 (max (1/2) (Q.signal est i j true x y)) - 1)

def splitAt (est : Q.Estimates) (ω : Q.Draws) (k : ℕ) (i : Q.Clock) (x y : V) :=
  let j := Q.scaleAt est i x y
  retry (consider (net G) x y (fun e => Q.present est i (some e) x)
    (Q.lengthAt est i j)) k (ω (i,j,x,y))

def stop (est : Q.Estimates) := first (fun t => est (.inl t)) (1/128)

/-- No outer answer indicates that the calibration deadline expired.
The inner `none` is the answer that no qualifying step was found. -/
def answer (est : Q.Estimates) (ω : Q.Draws) (k : ℕ) (x y : V) :=
  (Q.stop est).map fun i =>
    (i, bisect Q.P (Q.hit est i) (fun _ => Q.splitAt est ω k i)
      (7*(Nat.log 2 (Fintype.card V)+1)) x y)

end Search
end PathPrinting.Forest
