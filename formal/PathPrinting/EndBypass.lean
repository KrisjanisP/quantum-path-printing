module

public import PathPrinting.EndScale
public import PathPrinting.EndForward

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph GraphFlow Flow

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {x y u v : V}
  {p : G.Walk x y} {N : Net V G.edgeSet} {e : G.edgeSet}
  {F : G.edgeSet → ℝ} {H ε a b B M : ℝ}

/-- The first alternative is the large bypass from the batch;
the second uses a small local deficit. No division by the deficit
is needed, including on paths of zero deficit and at bridges. -/
theorem FinalRead.bypass (h : FinalRead p e u H ε a b) (ho : IsOrientation G N)
    (hp : p.IsPath) (he : e.val = s(u,v)) (adj : G.Adj u v)
    (hs : adj.toWalk.IsSubwalk p) (hF : Electric N x y F)
    (hgap : (8*H+p.length ≤ B/8 ∧
      ∀ r, BypassValue (G.deleteEdges {e.val}) (N.tail e) (N.head e) r →
        B/8 ≤ cappedBypass M r) ∨
      ((p.length:ℝ)-energy F)*(8*H+p.length) ≤ 1) :
    passes x u a b := by
  apply h.complete ho hp he adj hs
  intro z hz hze
  have hem : e.val ∈ p.edges := hs.edges_subset (by simp [he])
  obtain ⟨r,hr,hlo,hup⟩ := bypass_interval ho p hp hem hF hz hze
  rcases hgap with ⟨hB,hg⟩ | hd
  · have hh : B/8 ≤ 1+r := (hg (some r) hr).trans (min_le_right _ _)
    linarith
  · have hh : 0 < 8*H+p.length := by have := h.pos; positivity
    have hmul := (mul_le_mul_of_nonneg_right hlo hh.le).trans hd
    rw [div_mul_eq_mul_div,one_mul] at hmul
    have := (div_le_iff₀ (by linarith [hr.1] : 0 < 1+r)).mp hmul
    linarith

theorem short_enough {γ n : ℝ} (hg : 0 < γ) (hg' : γ ≤ 1) (hn : 0 ≤ n)
    (hl : n ≤ γ*B/8192) (hu : H ≤ 16*n/γ) : 8*H+n ≤ B/8 := by
  have hm := (le_div_iff₀ hg).mp hu
  have hmn := mul_le_of_le_one_left hn hg'
  exact le_of_mul_le_mul_right (by nlinarith) hg

end PathPrinting.Electrical
