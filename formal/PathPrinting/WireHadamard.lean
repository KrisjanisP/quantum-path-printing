module

public import PathPrinting.MixEnergy

@[expose] public section
noncomputable section
namespace PathPrinting.Comparison

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def wireH : (b : ℕ) → Fin b → (Fin (2^b) → H) → Fin (2^b) → H
  | 0, i, _ => Fin.elim0 i
  | b+1, i, x => Fin.cases
      (fun j => ∑ a : Fin 2, hadamardBit (splitBits b j).1 a •
        x ((splitBits b).symm (a, (splitBits b j).2)))
      (fun k j => wireH b k (fun q => x ((splitBits b).symm ((splitBits b j).1, q)))
        (splitBits b j).2) i

def wires : (b : ℕ) → List (Fin b)
  | 0 => []
  | b+1 => (wires b).map Fin.succ ++ [0]

def serialH (b : ℕ) (x : Fin (2^b) → H) :=
  (wires b).foldl (fun y i => wireH b i y) x

theorem wires_length (b : ℕ) : (wires b).length = b := by
  induction b with
  | zero => rfl
  | succ b ih => simp [wires, ih]

private theorem fold_slice (b : ℕ) (l : List (Fin b))
    (x : Fin (2^(b+1)) → H) (a : Fin 2) :
    (fun q => (l.map Fin.succ).foldl (fun y i => wireH (b+1) i y) x
      ((splitBits b).symm (a, q))) =
    l.foldl (fun y i => wireH b i y) (fun q => x ((splitBits b).symm (a, q))) := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons, List.foldl_cons]
    rw [ih]
    congr 1
    funext q
    simp [wireH]

theorem serialH_eq (b : ℕ) (x : Fin (2^b) → H) : serialH b x = spread b x := by
  induction b with
  | zero =>
    funext i
    have hi : i = 0 := Fin.eq_zero i
    subst i
    simp [serialH, wires, spread, hadamard]
  | succ b ih =>
    funext j
    simp only [serialH, wires, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change (∑ a : Fin 2, hadamardBit (splitBits b j).1 a •
      ((wires b).map Fin.succ).foldl (fun y i => wireH (b+1) i y) x
        ((splitBits b).symm (a, (splitBits b j).2))) = spread (b+1) x j
    have hs (a : Fin 2) :
        (fun q => ((wires b).map Fin.succ).foldl (fun y i => wireH (b+1) i y) x
          ((splitBits b).symm (a, q))) =
        spread b (fun q => x ((splitBits b).symm (a, q))) := by
      rw [fold_slice]
      exact ih _
    simp only [congrFun (hs _), spread]
    rw [← (splitBits b).symm.sum_comp (fun k => hadamard (b+1) j k • x k)]
    rw [Fintype.sum_prod_type]
    simp only [hadamard, Equiv.apply_symm_apply, Finset.smul_sum, mul_smul]

end PathPrinting.Comparison
