module

public import PathPrinting.RemovedCoordinate
public import PathPrinting.EndForward

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph Flow GraphFlow

variable {V : Type*} [Fintype V] {D : SimpleGraph V} {x y u v : V}
  {p : D.Walk x y} {N : Net V D.edgeSet} {e : D.edgeSet}
  {g F : D.edgeSet → ℝ} {a : V → ℝ} {η ζ Z : ℝ}

/-- In the reference direction supplied by the path, a negative drop
would cost more voltage on the two surviving sides than they can carry.
This avoids division by an unknown current or a choice of sign for N. -/
theorem forward_drop (ho : IsOrientation D N) (hp : p.IsPath)
    (he : e.val = s(u,v)) (adj : D.Adj u v) (hs : adj.toWalk.IsSubwalk p)
    (hg : Deleted N x y e g a) (hf : Electric N x y F)
    (hgap : η*p.length < (p.length:ℝ)-energy F)
    (hnear : (1-ζ)*p.length ≤ energy g) (hz : 2*ζ ≤ η) :
    (η-ζ)*p.length < a u - a v := by
  have habs : energy g - energy F ≤ |a u - a v| := by
    rw [← hg.increment hf]
    have heq : |grad N a e| = |a u - a v| := by
      have h := (Sym2.mk_eq_mk_iff (p := (N.tail e,N.head e)) (q := (u,v))).mp
        ((ho e).trans he)
      simp only [Prod.mk.injEq,Prod.swap_prod_mk] at h
      rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · rfl
      · exact abs_sub_comm _ _
    apply (le_abs_self _).trans
    rw [abs_mul,heq]
    exact mul_le_of_le_one_left (abs_nonneg _) (electric_current_abs_le_one hf e)
  obtain ⟨l,r,hl,hr,hl0,hr0,hlen⟩ := sides ho hp he adj hs
  have hl' := (abs_le.mp (hg.side hl hl0)).2
  have hr' := (abs_le.mp (hg.side hr hr0)).2
  have hlow : energy g - p.length + 1 ≤ a u - a v := by
    linarith only [deleted_energy hg,hl',hr',hlen]
  have hlarge : (η-ζ)*p.length < |a u-a v| := by linarith only [hgap,hnear,habs]
  rcases lt_abs.mp hlarge with h|h
  · exact h
  · linarith only [h,hlow,hnear,mul_le_mul_of_nonneg_right hz
      (Nat.cast_nonneg (α := ℝ) p.length)]

theorem admitted_drop (ho : IsOrientation D N) (hxy : x ≠ y) (hp : p.IsPath)
    (he : e.val = s(u,v)) (adj : D.Adj u v) (hs : adj.toWalk.IsSubwalk p)
    (hg : Deleted N x y e g a) (hZ : IsResistance D x y Z)
    (hgap : η*p.length < (p.length:ℝ)-Z)
    (hnear : ResistanceGE (D.deleteEdges {e.val}) x y ((1-ζ)*p.length))
    (hz : 2*ζ ≤ η) :
    (η-ζ)*p.length < a u - a v := by
  obtain ⟨F,hF,_⟩ := exists_electric_le_path D N ho p hp
  have hle := hZ.2.2 _ (electric_resistance N ho hxy hF).2.1
  exact forward_drop ho hp he adj hs hg hF (by linarith)
    ((removed_resistance ho hxy hg).2.2 _ hnear) hz

end PathPrinting.Electrical
