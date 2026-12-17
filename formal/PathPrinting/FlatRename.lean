module

public import PathPrinting.FlatCost

@[expose] public section
noncomputable section
namespace PathPrinting.Flat
open Scribe
variable {P : Pricing} {V S T : Type}

def relocate (e : S ↪ T) : FlatOp P V S → FlatOp P V T
  | .halt b w => .halt b w
  | .go v w y => .go v w (e y)
  | .ask p w ok next => .ask p w ok (fun i => e (next i))

def recode (r : Flat P V S) (e : S ↪ T) : Flat P V T :=
  Function.extend e (fun x => relocate e (r x)) (fun _ => .halt none 0)

theorem recode_apply (r : Flat P V S) (e : S ↪ T) (x : S) :
    recode r e (e x) = relocate e (r x) :=
  e.injective.extend_apply _ _ x

def transfer (e : S ↪ T) {A : Type} (f : S → A) (a : A) : T → A :=
  Function.extend e f (fun _ => a)

theorem transfer_apply (e : S ↪ T) {A : Type} (f : S → A) (a : A) (x : S) :
    transfer e f a (e x) = f x :=
  e.injective.extend_apply _ _ x

theorem Checked.recode {r : Flat P V S} {I : S → Prop} {bank credit : S → ℕ}
    (h : Checked r I bank credit) (e : S ↪ T) :
    Checked (Flat.recode r e) (transfer e I False) (transfer e bank 0)
      (transfer e credit 0) := by
  intro z hz
  have hr : ∃ x, e x = z := by
    by_contra hn
    have : transfer e I False z = False := by
      simp [transfer, Function.extend, hn]
    rw [this] at hz
    exact hz
  obtain ⟨x, rfl⟩ := hr
  have hi : I x := by simpa [transfer_apply] using hz
  have hs := h x hi
  rw [recode_apply]
  cases he : r x <;>
    simpa [he, relocate, Sound, Move, transfer_apply] using hs

theorem Value.recode {r : Flat P V S} {I : S → Prop} {f : S → Output V}
    (h : Value r I f) (e : S ↪ T) :
    Value (Flat.recode r e) (transfer e I False)
      (transfer e f (Paid.ret (none,[]))) := by
  intro z hz
  have hr : ∃ x, e x = z := by
    by_contra hn
    have : transfer e I False z = False := by
      simp [transfer, Function.extend, hn]
    rw [this] at hz
    exact hz
  obtain ⟨x, rfl⟩ := hr
  have hi : I x := by simpa [transfer_apply] using hz
  have hs := h x hi
  rw [recode_apply]
  cases he : r x <;>
    simpa [he, relocate, act, transfer_apply] using hs

end PathPrinting.Flat
