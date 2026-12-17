module

public import PathPrinting.WalkDraw

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Search

open SimpleGraph Hash Direction Confidence
open scoped Classical
variable {V A I : Type} [Fintype V] [Fintype I] {G : SimpleGraph V} (Q : Search G)
  {r L n : ℕ}

theorem observed_recipe (T : I → LabelTask V r) {g : Q.Reports I r → A}
    {cost : Q.Reports I r → ℕ} (tree : Q.Reads I r n (fun e => (g e,cost e)) cost) :
    Builds (WalkDraw V) (Q.observedLabel T n g cost) := by
  let _ : Fintype (Q.labelMenu I r n).Index := inferInstanceAs (Fintype (Q.LabelSlot I r))
  let v := fun d : Q.LabelSlot I r → Fin n → Bool => estimate n (padSlots false d)
  have he := expose_rows (P := WalkDraw V) (Q.labelMenu I r n) v
    (Q.labelMean T) (Q.label_range T) (fun _ x => meanOf x) (fun _ _ => rfl)
    (fun i => WalkDraw.label Q T i n)
  exact tree.tree.demand he

theorem label_recipe (T : I → LabelTask V r) {g : Q.Reports I r → A}
    {cost : Q.Reports I r → ℕ} (tree : Q.Reads I r n g cost) :
    Builds (WalkDraw V) (Q.labelCall T tree) :=
  Q.observed_recipe T tree.invoice.choose_spec.1

theorem read_recipe (δ : ℝ) (f : V ↪ Bits r) (τ : Fin L → Seed r) (a : Code r L) :
    Builds (WalkDraw V) (Q.readCall δ f τ a) :=
  Q.observed_recipe _ (Q.readBill_spec r (Q.labelTrials Unit r δ) ()).1

theorem code_recipe (δ : ℝ) (f : V ↪ Bits r) (τ : Fin L → Seed r) (u v : V) (U D : ℕ) :
    Builds (WalkDraw V) (Q.codeCall δ f τ u v U D) :=
  Q.observed_recipe _
    (Q.codeBill_spec (widthExp r (64*U)) U D (Q.labelTrials (TagId r L) r δ) L).1

end PathPrinting.Forest.Search
