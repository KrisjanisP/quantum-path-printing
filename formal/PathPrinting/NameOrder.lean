module

public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

namespace PathPrinting.Forest

variable (V : Type) [Fintype V]

/-- Keep the input names on an already numbered graph. For an abstract
vertex type the specification fixes an enumeration once. -/
noncomputable def vertexOrder : V ≃ Fin (Fintype.card V) := by
  classical
  exact if h : V = Fin (Fintype.card V) then Equiv.cast h else Fintype.equivFin V

theorem vertexOrder_fin {n : ℕ} (x : Fin n) : (vertexOrder (Fin n) x).val = x.val := by
  have h := Fintype.card_fin n
  have ht : Fin n = Fin (Fintype.card (Fin n)) := congrArg Fin h.symm
  rw [vertexOrder,dite_eq_left ht]
  change (cast (congrArg Fin h.symm) x).val = _
  generalize Fintype.card (Fin n) = m at h ⊢
  subst m
  rfl

/-- Sort the endpoints of an unordered pair by their distinct vertex names. -/
def orderedBy {V : Type} {n : ℕ} (f : V ↪ Fin n) : Sym2 V → V × V :=
  Sym2.lift ⟨fun x y => if f x ≤ f y then (x, y) else (y, x), by
    intro x y
    by_cases hxy : f x ≤ f y
    · by_cases hyx : f y ≤ f x
      · have h := f.injective (le_antisymm hxy hyx)
        subst y
        rfl
      · simp only [ite_eq_left hxy, ite_eq_right hyx]
    · have hyx := (le_total (f y) (f x)).resolve_right hxy
      simp only [ite_eq_right hxy, ite_eq_left hyx]⟩

theorem orderedBy_spec {V : Type} {n : ℕ} (f : V ↪ Fin n) (e : Sym2 V) :
    s((orderedBy f e).1, (orderedBy f e).2) = e := by
  induction e using Sym2.ind with | _ x y =>
    change s((if f x ≤ f y then (x, y) else (y, x)).1,
      (if f x ≤ f y then (x, y) else (y, x)).2) = s(x, y)
    by_cases h : f x ≤ f y
    · rw [ite_eq_left h]
    · rw [ite_eq_right h]
      exact Sym2.eq_swap

/-- Use the fixed vertex names when the vertex type is finite. -/
noncomputable def namedEnds {V : Type} (e : Sym2 V) : V × V := by
  classical
  exact if h : Finite V then
    letI := Fintype.ofFinite V
    orderedBy (vertexOrder V).toEmbedding e
  else e.out

theorem namedEnds_spec {V : Type} (e : Sym2 V) :
    s((namedEnds e).1, (namedEnds e).2) = e := by
  by_cases h : Finite V
  · simpa only [namedEnds, dite_eq_left h] using
      @orderedBy_spec V _ (@vertexOrder V (@Fintype.ofFinite V h)).toEmbedding e
  · simpa only [namedEnds, dite_eq_right h] using Sym2.mk_fst_out_snd_out e

theorem namedEnds_mk {V : Type} [Fintype V] (x y : V) :
    namedEnds s(x, y) =
      if (vertexOrder V x).val ≤ (vertexOrder V y).val then (x, y) else (y, x) := by
  have h : Finite V := inferInstance
  have hF : @Fintype.ofFinite V h = (inferInstance : Fintype V) := Subsingleton.elim _ _
  rw [namedEnds, dite_eq_left h, hF]
  rfl

theorem namedEnds_fin {n : ℕ} (x y : Fin n) :
    namedEnds s(x, y) = if x ≤ y then (x, y) else (y, x) := by
  simp only [namedEnds_mk, vertexOrder_fin, Fin.le_def]

def sortedEnds {n : ℕ} : Sym2 (Fin n) → Fin n × Fin n :=
  orderedBy (Function.Embedding.refl _)

theorem namedEnds_sorted {n : ℕ} (e : Sym2 (Fin n)) :
    namedEnds e = sortedEnds e := by
  induction e using Sym2.ind with | _ x y => exact namedEnds_fin x y

end PathPrinting.Forest
