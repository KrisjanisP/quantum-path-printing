module

public import PathPrinting.InspectProof
public import PathPrinting.InspectWire
public import PathPrinting.InspectPass

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Inspection.Sheet
open Kruskal Electrical SimpleGraph Balls Finset

def overlap (c : Sheet) (U : ℕ) := (2*c.w+3)*c.volume U

/-- Ledger of a complete scan or a separate replay. The expression
under the root is linear in L times the outer capacity mass. -/
def invoice (c : Sheet) (U : ℕ) (P : Settings) (m : ℝ) :=
  (c.l:ℝ)*rowCharge c.B c.d (effort P (((c.volume 1*c.overlap U:ℕ):ℝ)*(16*c.L/P.θ*m)))

theorem invoice_nonneg (c : Sheet) (U : ℕ) (P : Settings) (m : ℝ) :
    0 ≤ c.invoice U P m := by unfold invoice rowCharge effort; positivity

namespace Station
variable {c : Sheet} {n i M : ℕ} [NeZero n] {s : c.Station n} {z : c.Seed n}
    {G D : SimpleGraph (Fin n)} {a b x y : Fin n} {S : Set (Fin n)}
    {p : (tree ((s.order z).graph D) (s.order z).key).Walk a b}
    {C : Dial (Fin n)} {T : ℝ}

theorem windows (h : c.Setup C G D x y a b M T)
    (hs : Block (core G x y) S) (ha : a ∈ S) (hb : b ∈ S) (hr : s.RegularOrder D z)
    (hp : p.IsPath) (hl : p.length ≤ c.L) (hi : i < c.l) (U : ℕ) :
    let m := marks (s.chart z).key ((s.chart z).cut (i+1)) p
    m.card*c.size i ≤ c.volume 1*c.L ∧ Sparse m (U*c.size i) (c.volume U) := by
  intro m
  constructor
  · unfold m
    rw [marks_card hp]
    exact density h.fits h.rank hs h.sub ha hb hr hp hi p p.isSubwalk_rfl
      (c.size_le i hi) (by omega)
  intro j
  obtain ⟨u,v,q,hq,hlen,hwin⟩ :=
    marks_window hp (s.chart z).key ((s.chart z).cut (i+1)) (U*c.size i) j
  have hl' : q.length ≤ 2*U*c.size i := by rwa [mul_assoc]
  have hd := density h.fits h.rank hs h.sub ha hb hr hp hi q hq le_rfl hl'
  exact hwin.trans (Nat.le_of_mul_le_mul_right hd (c.size_pos i))

theorem budget (s : c.Station n) (h : c.Setup C G D x y a b M T)
    (hs : Block (core G x y) S) (ha : a ∈ S) (hb : b ∈ S)
    {g : Fin n → ℝ} (hg : Canopy G C.P C.c c.L g)
    (ho : ∀ v, ClockReuse.Ball G a v c.L → g v = 1)
    {U : ℕ} (hu : 512 ≤ (U:ℝ)*C.P.θ) :
    s.Budget C D a b (c.invoice U C.P (OnePin.normSq (weight C.c) g)) := by
  refine ⟨c.invoice_nonneg _ _ _,?_⟩
  intro z hr p hp hl
  have ht := (tree_le ((s.order z).graph D) (s.order z).key).trans ((s.order z).sub D)
  have hsup := hs.suppressed h.rank h.sub ha hb (p.reachable.mono ht)
  have cover (v) (hv : v ∈ p.support) := ho v (inside_walk (ht.trans h.sub) p hl v hv)
  have hw (i) (hi : i < c.l) := windows h hs ha hb hr hp.simple hl hi U
  refine Chart.bill (W := c.volume 1) (N := c.overlap U) hp h.clock.precision h.clock.capacity
    h.sub ((s.order z).sub D) hg cover c.size_le (fun i hi => (hw i hi).1) ?_
  intro i hi
  exact lanterns ht hp.simple h.distinct hsup h.clock.precision (c.size_pos i) hu (hw i hi).2

end Station
end PathPrinting.Blocks.Inspection.Sheet
