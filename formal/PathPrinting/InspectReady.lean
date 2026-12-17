module

public import PathPrinting.InspectFee

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Inspection
open Kruskal SimpleGraph Paid

variable {V : Type} {T D : SimpleGraph V} {a b u v : V}
    {g : Gauge V} {p : T.Walk a b} {j : ℕ} {A δ : ℝ}

/-- Locality is checked on the current piece. Every remainder
and every leftward pivot descent can use its clock. -/
def Pivots (g : Gauge V) (j : ℕ) (p : T.Walk a b) (A δ : ℝ) : Prop :=
  ∀ ⦃u v⦄ (w : T.Walk u v), w.IsSubwalk p → u ≠ v →
    Meets (g.step j u v) (fun e => Split g.key w e.1 e.2) A δ

theorem Pivots.sub (h : Pivots g j p A δ) {q : T.Walk u v} (hq : q.IsSubwalk p) :
    Pivots g j q A δ := fun _ _ z hz => h z (hz.trans hq)

theorem Pivots.locate [DecidableEq V] (h : Pivots g j p A δ) (ha : 0 ≤ A) (hd : 0 ≤ δ)
    (hp : p.IsPath) (hf : high g.key (g.cut j) p ≤ g.budget) :
    Meets (g.locate j a b) (First g.key (g.cut j) p) (g.budget*A) (g.budget*δ) :=
  find_meets ha hd hp hf h

variable [Fintype V] {ht : T ≤ D} {P : Sym2 V → Prop}

def Probes (g : Gauge V) (D : SimpleGraph V) (j : ℕ) (p : T.Walk a b) (A δ : ℝ) : Prop :=
  ∀ ⦃u v⦄ (w : T.Walk u v), w.IsSubwalk p → u ≠ v → ∀ e ∈ w.edges,
    ∃ L : ℝ, (w.length:ℝ) ≤ L ∧
      Meets (g.test j u v e) (Test (D.deleteEdges {e}) u v (4*L)) A δ

theorem Probes.sub (h : Probes g D j p A δ) {q : T.Walk u v} (hq : q.IsSubwalk p) :
    Probes g D j q A δ := fun _ _ z hz => h z (hz.trans hq)

theorem Probes.at_cut {l : T.Walk a u} {r : T.Walk v b} {he : T.Adj u v}
    (h : Probes g D j p A δ) (hp : p.IsPath) (hs : p = l.append (r.cons he)) :
    ∃ L : ℝ, (p.length:ℝ) ≤ L ∧
      Meets (g.test j a b s(u,v)) (Test (D.deleteEdges {s(u,v)}) a b (4*L)) A δ := by
  have hm : s(u,v) ∈ p.edges := by simp [hs,Walk.edges_append]
  apply h p p.isSubwalk_rfl _ _ hm
  intro h'
  rw [Walk.edges_eq_nil.mpr (hp.nil_iff_eq.mpr h')] at hm
  contradiction

variable {w ρ : ℕ → V → ℝ} {down : V → V → Paid (Reply V)}

def Lower (g : Gauge V) (ht : T ≤ D) (P : Sym2 V → Prop) (j : ℕ)
    (down : V → V → Paid (Reply V)) (p : T.Walk a b) (w ρ : ℕ → V → ℝ) : Prop :=
  ∀ ⦃u v⦄ (q : T.Walk u v), q.IsSubwalk p → (∀ e ∈ q.edges, g.key e < g.cut j) →
    Meets (down u v) (Report ht P q 0) (g.due w j q) (g.due ρ j q)

theorem Lower.sub (h : Lower g ht P j down p w ρ) {q : T.Walk u v} (hq : q.IsSubwalk p) :
    Lower g ht P j down q w ρ := fun _ _ z hz => h z (hz.trans hq)

theorem Lower.whole (h : Lower g ht P j down p w ρ) (hs : First g.key (g.cut j) p none)
    (t : ℕ) : Meets ((down a b).send (total t)) (Report ht P p t) (g.due w j p) (g.due ρ j p) :=
  (h p p.isSubwalk_rfl hs).send fun _ h => h.add t

end PathPrinting.Blocks.Inspection
