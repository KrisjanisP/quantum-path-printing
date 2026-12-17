module

public import PathPrinting.Replay
public import PathPrinting.TwoTapes

@[expose] public section
namespace PathPrinting.Forest

variable (V : Type) [Fintype V]

theorem vertexNumber_val (x : V) :
    (vertexNumber V x).val = (vertexOrder V x).val := by
  rfl

theorem vertexNumber_bound (x : V) :
    (vertexNumber V x).val < Fintype.card V := by
  rw [vertexNumber_val]
  exact (vertexOrder V x).isLt

theorem vertexLabels_byRank (x : V) :
    (byRank (vertexLabels V) x).val = (vertexNumber V x).val :=
  vertexLabels_rank x

/-- Every reply decodes to its original number exactly when it is in range. -/
theorem unrank_vertexLabels (out : Option ℕ) :
    (unrank (vertexLabels V) out).map (fun x => (vertexNumber V x).val) =
      out.filter (fun k => decide (k < Fintype.card V)) := by
  classical
  cases out with
  | none =>
    simp [unrank]
  | some k =>
    by_cases h : k < Fintype.card V
    · let x : V := (vertexOrder V).symm ⟨k, h⟩
      have hx : (byRank (vertexLabels V) x).val = k := by
        rw [vertexLabels_byRank, vertexNumber_val]
        simp [x]
      have hu : unrank (vertexLabels V) (some k) = some x := by
        rw [← hx, unrank_some]
      rw [hu]
      simp [Option.filter, ← vertexLabels_byRank, hx, h]
    · have hex : ¬ ∃ z, k = (byRank (vertexLabels V) z).val := by
        rintro ⟨z, hz⟩
        rw [vertexLabels_byRank] at hz
        exact h (hz ▸ vertexNumber_bound V z)
      simp [unrank, Option.filter, hex, h]

def decodeRank (n : ℕ) (out : Option ℕ) : Option (Fin n) :=
  out.bind fun k => if h : k < n then some ⟨k,h⟩ else none

theorem decodeRank_eq (n : ℕ) (out : Option ℕ) :
    decodeRank n out = unrank (vertexLabels (Fin n)) out := by
  have h := unrank_vertexLabels (Fin n) out
  simp only [vertexNumber_fin,Fintype.card_fin] at h
  apply Option.map_injective Fin.val_injective
  rw [h]
  cases out with
  | none => rfl
  | some k => by_cases hk : k < n <;> simp [decodeRank,Option.filter,hk]

end PathPrinting.Forest
