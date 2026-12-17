module

public import PathPrinting.MaskRoll

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Thin.Plan
open Kruskal SimpleGraph Electrical Paid

variable {n q : ℕ} [NeZero n] {P : Plan} {G : SimpleGraph (Fin n)} {x y : Fin n}
    {b : Mask n q} {r ν δ : ℝ} {a B X Y R : ℕ}

theorem Sized.old_edge (s : P.Sized n a r ν B X Y R) (h : Layer b r ν δ a)
    (e : Sym2 (Fin n)) (he : e ∈ G.edgeSet) :
    Meets (P.roll b).first (fun z => e ∈ (((P.roll b).old z).graph G).edgeSet)
      (P.j*q:ℕ) (r^P.j) := by
  apply draw_meets
  apply le_trans _ (h.lost e P.j)
  apply chance_mono
  intro z hz
  change e ∉ ((deck b P.m P.d z).graph G).edgeSet at hz
  rw [deck_graph _ _ _ s.old_fits s.label,absent he] at hz
  exact hz.not_gt

/-- For every first tape, a previously missing edge is absent from
the enlarged graph only if it was missed by all additional layers. -/
theorem Sized.new_edge (s : P.Sized n a r ν B X Y R) (h : Layer b r ν δ a)
    (u : Fin P.j → Fin q → Bool) (e : Sym2 (Fin n)) (he : e ∈ G.edgeSet) :
    Meets (P.roll b).more (fun v => e ∈ (((P.roll b).fresh u v).graph G).edgeSet)
      (P.l*q:ℕ) (r^P.l) := by
  apply draw_meets
  apply le_trans _ (h.lost e P.l)
  apply chance_mono
  intro v hv h'
  change e ∉ ((deck b P.m P.d (Fin.append u v)).graph G).edgeSet at hv
  rw [deck_graph _ _ _ s.fits s.label,absent he,birth_append] at hv
  split at hv <;> omega

def calls (P : Plan) :=
  frontFee (P.m+P.d+P.d) P.N + 2*sideFee (P.m+P.d+P.d) P.N P.w

def run (P : Plan) (b : Mask n q) (C : Dial (Fin n)) (G : SimpleGraph (Fin n))
    (x y : Fin n) (k : ℕ) :=
  retryNone ((P.roll b).run C G x y) k

theorem runs (P : Plan) (b : Mask n q) (C : Dial (Fin n)) (G : SimpleGraph (Fin n))
    (x y : Fin n) (k : ℕ) (hj : BinaryHeight P.J) (hl : BinaryHeight P.L)
    (hk : BinaryHeight P.K) (hh : BinaryHeight P.H) :
    Builds (Shot G C.c) (P.run b C G x y k) ∧
      Bound (P.run b C G x y k) (k*(P.j*q+P.l*q+P.calls*C.stride)) := by
  obtain ⟨hu,ha⟩ := draw_runs G C.c P.j q
  obtain ⟨hv,hb⟩ := draw_runs G C.c P.l q
  exact (P.roll b).runs C x y hj hl hk hh hu hv ha hb k

end PathPrinting.Blocks.Thin.Plan
