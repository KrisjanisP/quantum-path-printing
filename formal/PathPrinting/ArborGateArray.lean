module

public import PathPrinting.ArborGateRow
public import PathPrinting.ArborGatePins

@[expose] public section
namespace PathPrinting.Physical.LocalBit
open Forest.Screen
open Blocks.Triad (Hear)

variable {r L : ℕ}

abbrev ArrayRail (r L : ℕ) := (Fin r ⊕ Fin (r+2)) ⊕ Fin L ⊕ Rail L

def arrayBank (r L : ℕ) : ArrayStore (RowStore r) L ≃ Bits (ArrayRail r L) :=
  join (join (hashBank r) (Equiv.refl _)) (join (Equiv.refl _) (rail L))

def arrayRowPut (i : Fin L) : RowRail r → ArrayRail r L
  | .inl j => .inl (.inl j)
  | .inr (.inl j) => .inl (.inr j)
  | .inr (.inr ()) => .inr (.inl i)

def arrayRowPlace (i : Fin L) : Place (Fin r) (RowRail r) (Fin r) (ArrayRail r L) where
  put := arrayRowPut i
  inj := by
    rintro (j | (j | ⟨⟩)) (k | (k | ⟨⟩)) <;> simp [arrayRowPut]
  view := .input
  sep := by intros; simp

private def arrayRowPack (i : Fin L) (w : Word L) (b : Hear L)
    (v : Bits (RowRail r)) : Bits (ArrayRail r L) :=
  glue (glue (fun j => v (.inl j)) (fun j => v (.inr (.inl j))))
    (glue (Function.update w i (v (.inr (.inr ())))) (rail L b))

private theorem arrayRow_fits (x : Bits (Fin r)) (i : Fin L) (w : Word L) (b : Hear L) :
    (arrayRowPlace (r := r) i).Fits x x (arrayRowPack i w b) := by
  refine ⟨fun _ _ => rfl,?_,?_⟩
  · rintro v (j | (j | ⟨⟩))
    · rfl
    · rfl
    · exact Function.update_self i _ _
  · rintro v v' ((j | j) | (j | j)) h
    · exact False.elim (h (.inl j) rfl)
    · exact False.elim (h (.inr (.inl j)) rfl)
    · have hj : j ≠ i := fun e => h (.inr (.inr ())) (by rw [e]; rfl)
      simp only [arrayRowPack,glue,Function.update_of_ne hj]
    · rfl

private theorem arrayRow_pack (i : Fin L) (w : Word L) (b : Hear L) (z : RowStore r × Bool) :
    arrayRowPack i w b (rowBank r z) =
      arrayBank r L (z.1,Function.update w i z.2,b) := rfl

def arrayGatherPlace (r L : ℕ) : Place (Fin L) (Rail L) (Fin r) (ArrayRail r L) where
  put j := .inr (.inr j)
  inj := Sum.inr_injective.comp Sum.inr_injective
  view i := .work (.inr (.inl i))
  sep := by intros; simp

private def arrayGatherPack (z : RowStore r) (w : Word L)
    (v : Bits (Rail L)) : Bits (ArrayRail r L) :=
  glue ((join (hashBank r) (Equiv.refl _)) z) (glue w v)

private theorem arrayGather_fits (x : Bits (Fin r)) (z : RowStore r) (w : Word L) :
    (arrayGatherPlace r L).Fits w x (arrayGatherPack z w) := by
  refine ⟨fun _ _ => rfl,fun _ _ => rfl,?_⟩
  rintro v v' (j | (j | j)) h
  · rfl
  · rfl
  · exact False.elim (h j rfl)

def arrayGate : Stage (Row r) L → Gate (Fin r) (ArrayRail r L)
  | .one i g => (rowGate g).mount (arrayRowPlace i)
  | .gather g => (ripple g).mount (arrayGatherPlace r L)

theorem array_act (x : Hash.Bits r) (g : Stage (Row r) L) (z : ArrayStore (RowStore r) L) :
    (arrayGate g).act (hashWord x) (arrayBank r L z) =
      arrayBank r L (Stage.act Row.act x g z) := by
  obtain ⟨z,w,b⟩ := z
  cases g with
  | one i g =>
    have h := (arrayRow_fits (hashWord x) i w b).act (rowGate g) (rowBank r (z,w i))
    rw [arrayRow_pack,Function.update_eq_self,row_act,arrayRow_pack] at h
    exact h
  | gather g =>
    refine ((arrayGather_fits (hashWord x) z w).act (ripple g) (rail L b)).trans ?_
    have h := ripple_act (indexBits L w) g b
    rw [binary_index] at h
    exact congrArg (arrayGatherPack z w) h

end PathPrinting.Physical.LocalBit
