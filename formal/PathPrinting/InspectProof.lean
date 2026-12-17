module

public import PathPrinting.InspectTrial
public import PathPrinting.InspectRun
public import PathPrinting.InspectFlat

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Inspection.Sheet.Station
open Kruskal Electrical SimpleGraph Balls Paid
variable {c : Sheet} {n M : ℕ} [NeZero n] {C : Dial (Fin n)} {G D : SimpleGraph (Fin n)}
    {x y a b : Fin n} {T A : ℝ} {S : Set (Fin n)} {es : List (Sym2 (Fin n))}
    {s : c.Station n} {z : c.Seed n}

theorem selected (h : c.Setup C G D x y a b M T)
    (hs : Block (core G x y) S) (ha : a ∈ S) (hb : b ∈ S)
    (hp : Peel G S es) (hd : D = G.deleteEdges {f | f ∈ es})
    (hA : s.Budget C D a b A) (hz : s.accepted D a b z) :
    Meets ((s.scan C D a b z).send (record z)) (s.Valid C D a b G S es A) A (c.risk C.P n) := by
  obtain ⟨p,hp'⟩ := (spanning (key := (s.order z).key) |>.mpr hz.2).exists_isPath
  obtain ⟨hbands,hl⟩ := bands h.fits h.rank hs h.sub ha hb hz.1 hp'
  have hθ : 2*C.P.θ < 1/24 := by linarith [h.fine,h.clock.precision.pos]
  have hδ : (s.chart z).risk C.P c.l (Fintype.card (Fin n)) ≤ c.risk C.P n := by
    rw [Fintype.card_fin]
    exact le_rfl
  have hc := Chart.inspect hbands (hA.2 z hz.1 p hbands hl) h.clock.precision h.clock.capacity
    hd ((s.order z).sub D) hθ (s.keys h.fits z _) h.rank hs hp ha hb hl hδ
  refine hc.send ?_
  rintro (e|i) hi <;> exact hi

/-- Reject only after the unrestricted H test. A positive H test
guarantees a short witness for the retries. Exhaustion is a failure. -/
theorem meets (h : c.Setup C G D x y a b M T)
    (hs : Block (core G x y) S) (ha : a ∈ S) (hb : b ∈ S)
    (hp : Peel G S es) (hd : D = G.deleteEdges {f | f ∈ es})
    (hA : s.Budget C D a b A) :
    Meets (s.inspect C D a b) (s.Valid C D a b G S es A) (c.cost n T A) (c.error n C.P) := by
  have ht := h.clock.nonneg
  have hη := h.clock.precision.risk
  have hδ := c.risk_nonneg h.clock.precision n
  have hα := c.alpha_nonneg n
  have hρ := loss_nonneg s
  have hpos := hA.1
  rw [inspect,cost,error]
  refine h.measure.seq (by positivity) ?_
  rintro (_|_) ht'
  · refine ret_meets ?_ (by positivity) (by positivity)
    rintro ⟨p,hl⟩
    exact Bool.false_ne_true (ht'.forced p (by exact_mod_cast hl))
  rw [ite_eq_left rfl]
  refine (s.choose h (h.near hs ha hb ht')).seq hδ ?_
  rintro (_|z) hz
  · exact (hz trivial).elim
  · exact selected h hs ha hb hp hd hA hz

theorem accurate (h : c.Setup C G D x y a b M T)
    (hs : Block (core G x y) S) (ha : a ∈ S) (hb : b ∈ S)
    (hp : Peel G S es) (hd : D = G.deleteEdges {f | f ∈ es})
    (hA : s.Budget C D a b A) (hη : C.P.η ≤ 1/2^(20*c.h))
    (hδ : c.risk C.P n ≤ 1/2^(20*c.h)) :
    Meets (s.inspect C D a b) (s.Valid C D a b G S es A) (c.cost n T A) (2/2^c.h) := by
  have hn := add_nonneg (add_nonneg (c.alpha_nonneg n) (loss_nonneg s)) h.clock.precision.risk.le
  exact (meets h hs ha hb hp hd hA).weaken (fun _ z => z) le_rfl
    (inspection_error h.fits.wide h.fits.few hη hδ h.fits.survival hn)

end PathPrinting.Blocks.Inspection.Sheet.Station
