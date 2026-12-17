module

public import PathPrinting.MaskGood

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Thin
open Kruskal SimpleGraph Finset SeedWalk

def SoundWires {V : Type} [Fintype V] (D : SimpleGraph V) (w : ℕ)
    (f : Sym2 V → ℕ) (r : ℝ) (A l : ℕ) : Prop :=
  ∀ x y, Suppressed D x y w →
    ∀ F ∈ collect (cabling D x y), Regular f r A l (collect F)

theorem Layer.wires {Ω V : Type} [Fintype Ω] [Nonempty Ω] [Fintype V]
    {b : Ω → Sym2 V → Bool} {r ν δ : ℝ} {a l : ℕ}
    (h : Layer b r ν δ a) (hl : 8*l*ν ≤ 1) (D : SimpleGraph V) (w : ℕ) :
    chance {z : Fin l → Ω | ¬ SoundWires D w (birth b z) r (slack l a) l} ≤
      ((Fintype.card V * Fintype.card V : ℕ):ℝ)*(((3*w+1:ℕ):ℝ)*(l*δ)) := by
  let P (p : V × V) (z : Fin l → Ω) := Suppressed D p.1 p.2 w →
    ∀ F ∈ collect (cabling D p.1 p.2), Regular (birth b z) r (slack l a) l (collect F)
  have hd := h.risk
  have hp (p : V × V) (_ : p ∈ univ) :
      chance {z | ¬ P p z} ≤ ((3*w+1:ℕ):ℝ)*(l*δ) := by
    apply chance_imp (by positivity)
    intro hs
    have hc : (collect (cabling D p.1 p.2)).card ≤ 3*w+1 :=
      (size_collect _).trans_le hs.count
    apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hc)
      (by positivity))
    exact chance_forall _ (fun F z => Regular (birth b z) r (slack l a) l (collect F))
      (fun F _ => h.track hl (collect F))
  have he := chance_forall univ P hp
  rw [card_univ, Fintype.card_prod] at he
  apply le_trans _ he
  apply chance_mono
  intro z hz hg
  exact hz fun x y => hg (x,y) (mem_univ _)

theorem SoundWires.cost {V : Type} [Fintype V] [DecidableEq V]
    {D T : SimpleGraph V} {x y : V} {w A l : ℕ} {f : Sym2 V → ℕ} {r u M : ℝ}
    {p : T.Walk x y} (h : SoundWires D w f r A l) (hs : Suppressed D x y w)
    (ht : T ≤ D) (hp : p.IsPath) (hu : 0 ≤ u) (hm : 0 ≤ M) (E : Finset (Sym2 V))
    (hc : ∀ e ∈ E, e ∈ p.edges)
    (hprice : ∀ F : Finset (Sym2 V), Regular f r A l F → (∀ e ∈ F, e ∈ p.edges) →
      u*((E ∩ F).card:ℝ) ≤ M) :
    u*E.card ≤ ((3*w+1:ℕ):ℝ)*M := by
  have hcount : (collect (cabling D x y)).card ≤ 3*w+1 :=
    (size_collect _).trans_le hs.count
  apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hcount) hm)
  apply cover_sum hu E _ id
  · intro e he
    have hcore : e ∈ (core D x y).edgeSet :=
      core_edge.mpr ⟨p.mapLe ht, hp.mapLe ht, by simpa only [Walk.edges_mapLe_eq_edges] using hc e he⟩
    obtain ⟨F, ⟨hF, hmem⟩, _⟩ := (hs.partition e).mp hcore
    exact ⟨F, mem_collect.mpr hF, hmem⟩
  intro F hF
  change u*((E ∩ collect F).card:ℝ) ≤ M
  rcases (E ∩ collect F).eq_empty_or_nonempty with h0 | ⟨e, he⟩
  · simpa only [h0, card_empty, Nat.cast_zero, mul_zero] using hm
  obtain ⟨heE, heF⟩ := mem_inter.mp he
  apply hprice _ (h x y hs F hF)
  intro z hz
  exact whole_wire ht hp (mem_collect.mp hF) (hc e heE) (mem_collect.mp heF) z
    (mem_collect.mp hz)

end PathPrinting.Blocks.Thin
