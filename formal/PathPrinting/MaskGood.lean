module

public import PathPrinting.MaskCost

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Thin
open Kruskal SimpleGraph Finset SeedWalk

variable {Ω V : Type} [Fintype V] [DecidableEq V] {D G : SimpleGraph V} {s t x y : V}
    {w a l : ℕ} {b : Ω → Sym2 V → Bool} {r ν δ : ℝ}

structure Clean (D : SimpleGraph V) (s t : V) (f : Sym2 V → ℕ) (r : ℝ) (l a : ℕ) : Prop where
  rods : Rods D s t f r (slack l a) l
  few : Few D s t f l a
  path : D.Reachable s t → ∃ q : D.Walk s t, q.IsPath ∧ q.length = D.dist s t ∧
    Regular f r (slack l a) l q.edges.toFinset

def AllPairs (G : SimpleGraph V) (x y : V) (D : SimpleGraph V) (f : Sym2 V → ℕ)
    (r : ℝ) (l a : ℕ) : Prop :=
  ∀ ⦃s t⦄, OnRoute G x y s → OnRoute G x y t → Clean D s t f r l a

def pairRisk (n w l : ℕ) (δ : ℝ) := (n:ℝ)*((3*w+1:ℕ)*(l*δ)) + (l*δ+l*δ)

def allRisk (n w l : ℕ) (δ : ℝ) := (n*n:ℕ)*pairRisk n w l δ

theorem allRisk_nonneg {n : ℕ} (hd : 0 ≤ δ) : 0 ≤ allRisk n w l δ := by
  unfold allRisk pairRisk
  positivity

variable [Fintype Ω] [Nonempty Ω]

theorem chance_imp {P : Prop} {Q : Ω → Prop} (hd : 0 ≤ δ)
    (h : P → chance {ω | ¬ Q ω} ≤ δ) : chance {ω | ¬ (P → Q ω)} ≤ δ := by
  by_cases hp : P
  · simpa only [hp,true_implies] using h hp
  · rw [chance_avg]
    simpa [hp,avg_const] using hd

theorem Layer.clean (h : Layer b r ν δ a) (hw : Bounded (core D s t) w)
    (hl : 8*l*ν ≤ 1) (hs : (1-r+ν)*(3*w+1:ℝ) ≤ 1/2) :
    chance {z : Fin l → Ω | ¬ Clean D s t (birth b z) r l a} ≤
      pairRisk (Fintype.card V) w l δ := by
  have hd := h.risk
  have path : chance {z : Fin l → Ω | ¬ (D.Reachable s t → ∃ q : D.Walk s t,
      q.IsPath ∧ q.length = D.dist s t ∧ Regular (birth b z) r (slack l a) l q.edges.toFinset)}
      ≤ l*δ := by
    apply chance_imp (by positivity)
    intro hr
    obtain ⟨q,hq,he⟩ := hr.exists_path_of_dist
    apply le_trans _ (h.track hl q.edges.toFinset)
    exact chance_mono fun _ h h' => h ⟨q,hq,he,h'⟩
  apply le_trans _ (chance_both (h.rods hl hw) (chance_both (h.few hw hs l) path))
  exact chance_mono fun _ h h' => h ⟨h'.1,h'.2.1,h'.2.2⟩

/-- The pair and any future subwalk endpoints may subsequently be
selected by arbitrary measurements. -/
theorem Layer.all_pairs (h : Layer b r ν δ a) (hw : Bounded (core G x y) w)
    (hd : D ≤ G) (hl : 8*l*ν ≤ 1) (hs : (1-r+ν)*(3*w+1:ℝ) ≤ 1/2) :
    chance {z : Fin l → Ω | ¬ AllPairs G x y D (birth b z) r l a} ≤
      allRisk (Fintype.card V) w l δ := by
  let P (p : V × V) (z : Fin l → Ω) := OnRoute G x y p.1 → OnRoute G x y p.2 →
    Clean D p.1 p.2 (birth b z) r l a
  have hδ := h.risk
  have hp (p : V × V) (_ : p ∈ univ) :
      chance {z | ¬ P p z} ≤ pairRisk (Fintype.card V) w l δ := by
    have hn : 0 ≤ pairRisk (Fintype.card V) w l δ := by unfold pairRisk; positivity
    exact chance_imp hn fun hu => chance_imp hn fun hv => h.clean (hw.inherit hd hu hv) hl hs
  have he := chance_forall univ P hp
  rw [card_univ,Fintype.card_prod] at he
  apply le_trans _ he
  apply chance_mono
  intro z hz h'
  exact hz fun u v => h' (u,v) (mem_univ _)

end PathPrinting.Blocks.Thin
