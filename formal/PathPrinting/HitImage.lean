module

public import PathPrinting.HitLimit
public import PathPrinting.TestIndex

@[expose] public section
noncomputable section
namespace PathPrinting.Hidden
open Deferred
variable {I A R V X Y : Type} [Fintype X] [Fintype Y] {T : ℕ}

private theorem hit_event (d : PMF (Tree I A R T)) (o : I → A) (w : R) [DecidableEq R] :
    (d.map (fun t => t.run o)) w = (d.map (fun t => decide (w = t.run o))) true := by
  rw [PMF.map_apply,PMF.map_apply]
  refine tsum_congr fun t => ?_
  by_cases h : w = t.run o <;> simp [h]

/-- Take a limit in the simplex of *realized* Boolean hit tables. The
limiting PMF lifts back to actual trees even for infinite reply types. -/
theorem tree_limit (o : X → I → A) (w : Y → R) (d : ℕ → PMF (Tree I A R T)) :
    ∃ q : PMF (Tree I A R T), ∀ x y,
      Approaches (fun j u => (d j).map (fun t => t.run u)) (o x) (w y) → Wins q (o x) (w y) := by
  classical
  let hit (t : Tree I A R T) (z : X × Y) := decide (w z.2 = t.run (o z.1))
  let e := Set.rangeFactorization hit
  let lift := Function.surjInv (Set.rangeFactorization_surjective (f := hit))
  have hl (a : Set.range hit) : hit (lift a) = a.val :=
    congrArg Subtype.val (Function.surjInv_eq (Set.rangeFactorization_surjective (f := hit)) a)
  let _ : Fintype (Set.range hit) := Fintype.ofFinite _
  obtain ⟨q,k,hk,hlim⟩ := pmf_subsequence (fun j => (d j).map e)
  refine ⟨q.map lift,fun x y h => ?_⟩
  let test (a : Set.range hit) := a.val (x,y)
  have he : ((q.map lift).map (fun t => t.run (o x))) (w y) = (q.map test) true := by
    rw [hit_event,PMF.map_comp]
    have hf : (fun t => decide (w y = Tree.run t (o x))) ∘ lift = test :=
      funext fun a => congrFun (hl a) (x,y)
    rw [hf]
  rw [Wins,he]
  apply h.bound hk (hlim test)
  intro j
  rw [hit_event,PMF.map_comp]
  exact le_rfl

namespace Toss
def Approves (s : ℕ → Toss I A V T) : (I → A) → List V → Prop :=
  Approaches (fun j u => (s j).run u [])

theorem limit (o : X → I → A) (w : Y → List V) (s : ℕ → Toss I A V T) :
    ∃ q : PMF (Tree I A (List V) T), ∀ x y, Approves s (o x) (w y) → Hidden.Wins q (o x) (w y) := by
  choose d hd using fun j => (s j).freeze []
  obtain ⟨q,hq⟩ := tree_limit o w d
  simp only [hd] at hq
  exact ⟨q,hq⟩

end Toss
end PathPrinting.Hidden
