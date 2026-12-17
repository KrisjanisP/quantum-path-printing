module

public import PathPrinting.Direction
public import PathPrinting.EdgeCodes

@[expose] public section
namespace PathPrinting.Forest

open Hash

variable {V : Type} {r : ℕ} (f : V ↪ Bits r)

noncomputable def extendWeight (c : V → ℕ) (x : Bits r) : ℕ := by
  classical
  exact if h : ∃ v, f v = x then c h.choose else 0

@[simp] theorem extendWeight_apply (c : V → ℕ) (v : V) :
    extendWeight f c (f v) = c v := by
  classical
  unfold extendWeight
  have h : ∃ w, f w = f v := ⟨v, rfl⟩
  simp only [dite_eq_left h]
  congr 1
  exact f.injective h.choose_spec

theorem map_mass (c : V → ℕ) (A : Finset V) :
    gridMass (A.map f) (extendWeight f c) = ∑ v ∈ A, c v := by
  classical
  simp [gridMass]

theorem map_label {k : ℕ} (A : Finset V) (g : Bits r → Fin (2^k))
    (P : Bits r → Prop) (out : Option ℕ) :
    LabelResult (fun v => g (f v)) (fun v => v ∈ A ∧ P (f v)) out ↔
      LabelResult g (fun x => x ∈ A.map f ∧ P x) out := by
  classical
  simp [LabelResult, Finset.mem_map]

end PathPrinting.Forest
