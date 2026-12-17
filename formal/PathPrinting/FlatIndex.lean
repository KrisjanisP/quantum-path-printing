module

public import PathPrinting.FlatRegister

@[expose] public section
noncomputable section
namespace PathPrinting.Flat
open Scribe
variable {P : Pricing} {V S T J : Type}

def indexed (r : J → Flat P V S) : Flat P V (J × S) :=
  fun y => relocate (⟨fun x => (y.1, x), fun _ _ h => congrArg Prod.snd h⟩ : S ↪ J × S)
    (r y.1 y.2)

theorem indexed_checked {r : J → Flat P V S} {I : S → Prop}
    {bank credit : S → ℕ} (h : ∀ j, Checked (r j) I bank credit) :
    Checked (indexed r) (I ∘ Prod.snd) (bank ∘ Prod.snd) (credit ∘ Prod.snd) := by
  intro ⟨j, x⟩ hi
  have hs := h j x hi
  cases he : r j x <;>
    simp only [indexed, he, relocate, Sound, Move, Function.comp_def] at * <;>
    exact hs

theorem indexed_value {r : J → Flat P V S} {I : S → Prop}
    {f : J → S → Output V} (h : ∀ j, Value (r j) I (f j)) :
    Value (indexed r) (I ∘ Prod.snd) (fun y => f y.1 y.2) := by
  intro ⟨j, x⟩ hi
  have hs := h j x hi
  cases he : r j x <;>
    simp only [indexed, he, relocate, act, Function.comp_def] at * <;>
    exact hs

theorem indexed_encoded {r : J → Flat P V S} {I : S → Prop}
    {bank credit : S → ℕ} {f : J → S → Output V} {x : S} {m a : ℕ}
    (h : ∀ j, Checked (r j) I bank credit) (hv : ∀ j, Value (r j) I (f j))
    (hi : I x) (hm : bank x ≤ m) (ha : credit x ≤ a)
    (e : (J × S) ↪ T) (j : J) :
    Implements (recode (indexed r) e) (e (j, x)) (f j x) m a := by
  exact (indexed_checked h).encoded (indexed_value hv) (x := (j, x)) hi hm ha e

end PathPrinting.Flat
