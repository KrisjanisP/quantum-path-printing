module

public import PathPrinting.BudgetArea

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Scheme
open SimpleGraph GraphFlow Balls Slots Ten

variable {V : Type} [Fintype V] {G D : SimpleGraph V} {s t x y u v : V}
  {p : G.Walk s t} {w : D.Walk x y} {c : V → ℕ} {β μ a M δ T L H : ℝ}
  {C : Scheme} {X : Fin 10 → ℝ}

/-- Proof-only pessimistic mark. Even if a light decision actually
succeeds here, pay for the entire tournament whenever the deficit
allows one. This test is never part of the controller. -/
def mark (C : Scheme) (D : SimpleGraph V) (x y : V) : Bool := by
  classical
  exact decide (Visit.heavy C.η ⟨D,x,y⟩)

theorem marked_iff : C.mark D x y = true ↔ C.η*D.dist x y ≤ reserve D x y := by
  classical
  unfold mark
  exact decide_eq_true_iff

def extra (C : Scheme) (G : SimpleGraph V) (c : V → ℕ) (a : ℝ) (D : SimpleGraph V)
    (x y : V) := if C.mark D x y then C.reserveAt G c a ⟨D,x,y⟩ else 0

def charge (C : Scheme) (G : SimpleGraph V) (c : V → ℕ) (a : ℝ) (D : SimpleGraph V)
    (x y : V) := C.light*C.ordinaryAt G c ⟨D,x,y⟩ + C.heavy*C.extra G c a D x y

/-- The two sums record all ordinary nodes and all possible second-stage
nodes respectively. T includes an allowance for checking every write. -/
def Invoice (C : Scheme) (G : SimpleGraph V) (c : V → ℕ) (a : ℝ)
    (D : SimpleGraph V) (x y : V) (T : ℝ) :=
  ∃ l r : Prefix V, l.Valid 0 C.R D x y ∧ r.Valid C.η C.R D x y ∧
    T ≤ C.light*l.bill (C.ordinaryAt G c) D x y + C.heavy*r.bill (C.reserveAt G c a) D x y

theorem Invoice.zero (C : Scheme) (G D : SimpleGraph V) (c : V → ℕ) (a : ℝ) (x y : V) :
    C.Invoice G c a D x y 0 :=
  ⟨.stop false,.stop false,fun h => by contradiction,fun h => by contradiction,
    by simp [Prefix.bill]⟩

theorem Invoice.join (hs : Split D x y C.R (u,v)) (hd : 0 < D.dist x y)
    (hl : C.Invoice G c a (D.deleteEdges {s(u,v)}) x u L)
    (hr : C.Invoice G c a (D.deleteEdges {s(u,v)}) v y H)
    (ht : T ≤ C.charge G c a D x y + L + H) :
    C.Invoice G c a D x y T := by
  obtain ⟨l₁,l₂,h₁,h₂,bl⟩ := hl
  obtain ⟨r₁,r₂,h₃,h₄,br⟩ := hr
  refine ⟨.branch true u v l₁ r₁,.branch (C.mark D x y) u v l₂ r₂,
    ⟨fun _ => ⟨hd,?_⟩,hs,h₁,h₃⟩,⟨fun hm => ⟨hd,marked_iff.mp hm⟩,hs,h₂,h₄⟩,?_⟩
  · simp only [Visit.heavy,zero_mul,Visit.loss]
    exact reserve_nonneg (dist_ne_zero_iff_ne_and_reachable.mp hd.ne').2
  · simp only [Prefix.bill,ite_true]
    unfold charge extra at ht
    linarith only [ht,bl,br]

theorem Sound.within (h : C.Sound p c β μ a M δ) (hw : TrueCall G s t w μ)
    (hl : 0 < w.length) (hx : Readings G (weight c) x y w.length C.R.reach C.N a X)
    (hs : reserve D x y ≤ C.ζ*w.length) (ht : C.Invoice G c a D x y T) :
    T ≤ C.B * potential C.N X := by
  obtain ⟨_,_,h₁,h₂,ht⟩ := ht
  apply ht.trans
  apply (add_le_add (mul_le_mul_of_nonneg_left (h.ordinary_bill hw hl hx h₁) C.light_nonneg)
    (mul_le_mul_of_nonneg_left (h.heavy_bill hw hl hx h₂ hs) h.heavy_nonneg)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right h.limit (hx.positive h.room.size).le)
  exact le_of_eq (by ring)

end PathPrinting.Electrical.Scheme
