module

public import PathPrinting.InspectPair

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Inspection.Sheet
open Kruskal Electrical SimpleGraph Balls Paid
variable {c : Sheet} {n M : ℕ} {C : Dial (Fin n)} {G D : SimpleGraph (Fin n)}
    {x y a b : Fin n} {T A : ℝ} {S : Set (Fin n)}

theorem Setup.near (h : c.Setup C G D x y a b M T)
    (hs : Block (core G x y) S) (ha : a ∈ S) (hb : b ∈ S) (hy : Test D a b c.H true) :
    Near D a b c.J := by
  obtain ⟨hr,hd⟩ := hy.short h.rank h.sub (hs.onRoute ha) (hs.onRoute hb)
  obtain ⟨p,hp⟩ := hr.exists_walk_length_eq_dist
  refine ⟨p,hp.trans_le ?_⟩
  unfold J
  exact_mod_cast hd

theorem Setup.measure (h : c.Setup C G D x y a b M T) :
    Meets (ask C.P C.c c.H C.i D a b) (Test D a b c.H) T C.P.η :=
  ask_meets h.clock h.sub h.distinct h.fits.pos
    (h.fits.short.1.trans (h.fits.short.2.trans h.room)) h.fine h.left h.right

theorem alpha_nonneg (c : Sheet) (n : ℕ) : 0 ≤ c.α n := by unfold α δ; positivity

theorem loss_nonneg (s : c.Station n) : 0 ≤ c.loss := by
  have hr : 0 ≤ c.r := by linarith [s.law.rate.1]
  unfold loss
  positivity

theorem risk_nonneg (c : Sheet) (h : Precision C.P) (n : ℕ) : 0 ≤ c.risk C.P n := by
  have := batch_nonneg h
  unfold risk
  positivity

namespace Station
variable (s : c.Station n)

theorem attempt_meets (h : c.Setup C G D x y a b M T) {need : Prop} {α : ℝ}
    (hd : Meets (Thin.draw c.l (width n c.h))
      (fun z => s.RegularOrder D z ∧ (need → Near ((s.order z).graph D) a b c.J)) (c.tape n) α) :
    Meets (s.attempt C D a b) (Trial need (s.accepted D a b))
      ((c.tape n:ℝ)+T) (α+C.P.η) := by
  refine hd.seq h.clock.precision.risk.le ?_
  rintro z ⟨hz,hl⟩
  refine (ask_meets h.clock (((s.order z).sub D).trans h.sub) h.distinct c.L_ge h.room
    h.fine h.left h.right).send ?_
  rintro (_|_) ht
  · intro hn
    obtain ⟨q,hq⟩ := hl hn
    exact Bool.false_ne_true (ht.forced q (by exact_mod_cast hq.trans h.fits.short.2))
  · exact ⟨hz,ht.yes⟩

/-- Every attempt needs the wire bound. Losing the fixed short path
is charged only to the independent chance of exhausting all attempts. -/
theorem choose (h : c.Setup C G D x y a b M T) (hn : Near D a b c.J) :
    Meets (retryNone (s.attempt C D a b) c.h) (Trial True (s.accepted D a b))
      (c.h*((c.tape n:ℝ)+T)) (c.h*(c.α n+C.P.η)+(c.α n+c.loss+C.P.η)^c.h) := by
  have ha := c.alpha_nonneg n
  have hb := h.clock.precision.risk
  have hc := loss_nonneg s
  have ht := h.clock.nonneg
  refine retryNone_meets (by positivity) (by positivity) (by positivity)
    (s.attempt_meets h ?_) (s.attempt_meets h ?_) _
  · exact (s.wires h.fits D).weaken (fun _ hz => ⟨hz,False.elim⟩) le_rfl le_rfl
  · exact (s.live h.fits hn).weaken (fun _ hz => ⟨hz.1,fun _ => hz.2⟩) le_rfl le_rfl

end Station
end PathPrinting.Blocks.Inspection.Sheet
