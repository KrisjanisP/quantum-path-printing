module

public import PathPrinting.WalkDraw

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Terminal

open SimpleGraph Schedule Confidence
open scoped Classical
variable {V A I : Type} [Fintype V] [Fintype I] {G : SimpleGraph V}

theorem probe_recipe (H : I → SimpleGraph V) (s t : V) (c : V → ℕ)
    (h : I → ℕ) (J n : ℕ) (f : Matrix I J → A × ℕ)
    (ht : Tree (menu I J n) f (fun w => (f w).2)) :
    Builds (WalkDraw V) (probeCall H s t c h J n f) := by
  let _ : Fintype (menu I J n).Index := inferInstanceAs (Fintype (I × Index J))
  let v : (I × Index J → Fin n → Bool) → Matrix I J :=
    fun d => reports n (padSlots false d)
  let p := fun i : I × Index J => sample (H i.1) s t c (h i.1) J i.2
  have hp (i : I × Index J) : p i ∈ Set.Icc (0:ℝ) 1 :=
    (terminalLayout (H i.1) s t c (h i.1)).probeP_mem J 10 (h i.1) i.2
  have he := expose_rows (P := WalkDraw V) (menu I J n) v p hp
    (fun _ x => meanOf x) (fun _ _ => rfl)
    (fun i => WalkDraw.probe (H i.1) s t c (h i.1) J n i.2)
  exact ht.demand he

theorem scale_recipe (G : SimpleGraph V) (s t : V) (c : V → ℕ) (K M : ℕ) (δ : ℝ) :
    Builds (WalkDraw V) (scaleCall G s t c K M δ) := by
  unfold scaleCall
  apply probe_recipe
  exact scale_tree _ _ _

theorem root_recipe {k : ℕ} (Q : CutPlan G) (σ : Fin k → Q.Seeds) (c : V → ℕ)
    (T K M : ℕ) (δ : ℝ) : Builds (WalkDraw V) (rootCall Q σ c T K M δ) := by
  unfold rootCall
  apply probe_recipe
  exact roots_tree _ _ _

end PathPrinting.Forest.Terminal
