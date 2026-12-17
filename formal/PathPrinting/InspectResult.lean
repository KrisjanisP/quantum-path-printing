module

public import PathPrinting.InspectBound

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Inspection
open SimpleGraph Kruskal Electrical Balls Paid
variable {V : Type} [Fintype V] [DecidableEq V] {G D E : SimpleGraph V}
    {a b s t : V} {S : Set V} {es : List (Sym2 V)} {c : V → ℕ} {P : Settings}
    {n k L : ℕ} {A δ : ℝ}

def Restart (G : SimpleGraph V) (S : Set V) (es : List (Sym2 V)) (k : ℕ)
    (a : V) (L : ℕ) (e : Sym2 V) : Prop :=
  Peel G S (e :: es) ∧ es.length < k ∧ ∀ x ∈ e, ClockReuse.Ball G a x L

/-- The saved key can be used after further independent measurements.
The witness walk and its word are not fields of the stored reply. -/
def Saved (D : SimpleGraph V) (a b : V) (i : ℕ) (g : Gauge V) (n : ℕ) (A δ : ℝ) :=
  ∃ p : D.Walk a b, i = p.length ∧ p.length = D.dist a b ∧
    Meets (g.print n a b) (· = (true,p.support.tail)) A δ

def Checked (G D : SimpleGraph V) (S : Set V) (es : List (Sym2 V)) (k : ℕ)
    (a b : V) (L : ℕ) (g : Gauge V) (n : ℕ) (A δ : ℝ) : Reply V → Prop
  | .inl e => Restart G S es k a L e
  | .inr i => Saved D a b i g n A δ

theorem Chart.inspect {z : Chart V} {p : (tree E z.key).Walk a b}
    (hb : z.Bands n p) (hA : z.Bill P c D E n p A) (hP : Precision P)
    (hc : Capacity G c) (hd : D = G.deleteEdges {f | f ∈ es}) (he : E ≤ D)
    (hθ : 2*P.θ < 1/24) (hz : Fits E z.key z.d z.decode)
    (hw : Bounded (core G s t) k) (hs : Block (core G s t) S) (hp : Peel G S es)
    (ha : a ∈ S) (hb' : b ∈ S) (hl : p.length ≤ L)
    (hδ : z.risk P n (Fintype.card V) ≤ δ) :
    let g := z.gauge P c D E
    Meets (g.scan n a b) (Checked G D S es k a b L g n A δ) A δ := by
  intro g
  have hdg : D ≤ G := hd ▸ G.deleteEdges_le _
  obtain ⟨w,hw',hcost⟩ := hA
  obtain ⟨along,exams⟩ := certify hb hw' hP hc hdg he hθ hz
  have herr := (error_le hb.simple hP D c n).trans hδ
  have ht := (tree_le E z.key).trans he
  refine (Gauge.scan_exact ht along exams).weaken ?_ hcost herr
  rintro (e|i) hi
  · have loose : Loose D p e := hi
    obtain ⟨hpeel,hk⟩ := loose.peel hw hs hp hd ha hb' ht hb.simple
    exact ⟨hpeel,hk,fun x hx =>
      inside_walk (ht.trans hdg) p hl x (Walk.mem_support_of_mem_edges loose.1 hx)⟩
  · have hr : i = p.length ∧ p.length = D.dist a b := hi
    refine ⟨p.mapLe ht,?_,?_,?_⟩
    · rw [Walk.length_mapLe,hr.1]
    · rw [Walk.length_mapLe,hr.2]
    rw [Walk.support_mapLe_eq_support]
    exact (Gauge.print_meets along).weaken (fun _ h => h) hcost herr

end PathPrinting.Blocks.Inspection
