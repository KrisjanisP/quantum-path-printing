module

public import PathPrinting.MaskSites
public import PathPrinting.MaskTrack

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Thin
open Kruskal SimpleGraph Finset SeedWalk

variable {Ω V : Type} [Fintype V] {G : SimpleGraph V} {s t : V} {w a A l : ℕ}
    {b : Ω → Sym2 V → Bool} {r ν δ : ℝ} {f : Sym2 V → ℕ}

def Rods (G : SimpleGraph V) (s t : V) (f : Sym2 V → ℕ) (r : ℝ) (A l : ℕ) : Prop :=
  ∀ S ∈ sites G s t, ∀ x y, Passage G s t S x y →
    ∀ F ∈ collect (cabling G x y), Regular f r A l (collect F)

theorem Layer.rods [Fintype Ω] [Nonempty Ω] (h : Layer b r ν δ a)
    (hl : 8*l*ν ≤ 1) (hw : Bounded (core G s t) w) :
    chance {z : Fin l → Ω | ¬ Rods G s t (birth b z) r (slack l a) l} ≤
      Fintype.card V * (((3*w+1:ℕ):ℝ)*(l*δ)) := by
  have hd := h.risk
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (Nat.cast_le (α := ℝ) |>.mpr (sites_bound G s t)) (by positivity))
  unfold Rods
  apply chance_forall
  intro S hs
  obtain ⟨x,y,hS⟩ := (show Block (core G s t) S from mem_collect.mp hs).passage
  have hc : (collect (cabling G x y)).card ≤ 3*w+1 :=
    (size_collect _).trans_le (hS.suppressed hw).count
  apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hc)
    (by positivity))
  apply le_trans _ (chance_forall (collect (cabling G x y))
    (fun F (z : Fin l → Ω) => Regular (birth b z) r (slack l a) l (collect F))
    (fun _ _ => h.track hl _))
  apply chance_mono
  intro z hz hg
  apply hz
  intro x' y' h'
  obtain ⟨rfl,rfl⟩ := hS.unique h'
  exact hg

theorem cover_sum {I J : Type} [Finite I] [DecidableEq I] {u M : ℝ}
    (hu : 0 ≤ u) (E : Finset I) (U : Finset J) (C : J → Set I)
    (hc : ∀ e ∈ E, ∃ i ∈ U, e ∈ C i)
    (hp : ∀ i ∈ U, u*((E ∩ collect (C i)).card:ℝ) ≤ M) :
    u*E.card ≤ U.card*M := by
  let F (i : J) := E ∩ collect (C i)
  have hs : E ⊆ U.biUnion F := by
    intro e he
    obtain ⟨i,hi,hm⟩ := hc e he
    exact mem_biUnion.mpr ⟨i,hi,mem_inter.mpr ⟨he,mem_collect.mpr hm⟩⟩
  apply le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr
    ((card_le_card hs).trans card_biUnion_le)) hu)
  rw [Nat.cast_sum,mul_sum]
  simpa only [nsmul_eq_mul] using sum_le_card_nsmul U
    (fun i => u*((F i).card:ℝ)) M hp

variable [DecidableEq V] {T : SimpleGraph V} {p : T.Walk s t}

/-- E is a collection of route edges whose blocks are disconnected
at j and whose tree segments are present by j+1. The same covering
argument will count whole blocks for length and new edges for depth. -/
theorem Rods.cost {j : ℕ} {u M : ℝ} (h : Rods G s t f r A l) (hw : Bounded (core G s t) w)
    (ht : T ≤ G) (hp : p.IsPath) (hu : 0 ≤ u) (hm : 0 ≤ M) (E : Finset (Sym2 V))
    (hc : ∀ e ∈ E, e ∈ p.edges ∧ ∃ S ∈ closed G s t (below G f j), e ∈ inside G S ∧
      ∀ z ∈ p.edges, z ∈ inside G S → f z < j+1)
    (hprice : ∀ F : Finset (Sym2 V), Regular f r A l F → (∀ e ∈ F, f e < j+1) →
      u*((E ∩ F).card:ℝ) ≤ M) :
    u*E.card ≤ (closed G s t (below G f j)).card * (3*w+1:ℕ) * M := by
  rw [mul_assoc]
  apply cover_sum hu E _ (inside G)
  · intro e he
    obtain ⟨_,S,hs,hi,_⟩ := hc e he
    exact ⟨S,hs,hi⟩
  intro S hs
  obtain ⟨x,y,hS,_⟩ := in_closed.mp hs
  obtain ⟨q,hq,heq⟩ := block_walk hS ht hp
  have hcount : (collect (cabling G x y)).card ≤ 3*w+1 :=
    (size_collect _).trans_le (hS.suppressed hw).count
  apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hcount) hm)
  apply cover_sum hu _ _ id
  · intro e he
    have he' := mem_collect.mp (mem_inter.mp he).2
    rw [← hS.edges] at he'
    obtain ⟨F,⟨hf,he⟩,_⟩ := wire_partition.mp he'
    exact ⟨F,mem_collect.mpr hf,he⟩
  intro F hF
  change u*(((E ∩ collect (inside G S)) ∩ collect F).card:ℝ) ≤ M
  have hsub : F ⊆ inside G S := by
    rw [← hS.edges]
    exact (wire_inside (H := core G x y) (mem_collect.mp hF)).2
  have he : (E ∩ collect (inside G S)) ∩ collect F = E ∩ collect F := by
    ext e
    simp only [mem_inter,mem_collect]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,hsub h.2⟩,h.2⟩⟩
  rw [he]
  rcases (E ∩ collect F).eq_empty_or_nonempty with h0|⟨e,he⟩
  · simpa only [h0,card_empty,Nat.cast_zero,mul_zero] using hm
  obtain ⟨he,hef⟩ := mem_inter.mp he
  obtain ⟨hep,S',hs',hi',hl⟩ := hc e he
  have hef' := mem_collect.mp hef
  have hm' : e ∈ (core G s t).edgeSet :=
    core_edge.mpr ⟨p.mapLe ht,hp.mapLe ht,by rwa [Walk.edges_mapLe_eq_edges]⟩
  have hSS := (unique_block hm').unique (show Block (core G s t) S' ∧ e ∈ inside G S' from
    ⟨closed_block hs',hi'⟩) (show Block (core G s t) S ∧ e ∈ inside G S from ⟨hS.block,hsub hef'⟩)
  subst S'
  apply hprice _ (h S (mem_collect.mpr hS.block) x y hS _ hF)
  intro z hz
  have hz' := whole_wire ht hq (mem_collect.mp hF) ((heq _).mpr ⟨hep,hi'⟩) hef' z
    (mem_collect.mp hz)
  exact hl _ ((heq _).mp hz').1 ((heq _).mp hz').2

end PathPrinting.Blocks.Thin
