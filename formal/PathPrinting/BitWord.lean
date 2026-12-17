module

public import PathPrinting.BitTape

@[expose] public section
namespace PathPrinting.Bits

variable {S : Type} {w : ℕ} {A : Bank S w}
  {x y : Word S w} {u : S → Bool}

theorem Emit.left (hx : x ∈ A) (p : ℕ) : Emit A (fun s => x s <<< p) := by
  intro i hi
  simp only [BitVec.getLsbD_shiftLeft]
  exact .one (Wire.bit hx (i-p)) (fun b => decide (i < w) && !decide (i < p) && b)

theorem Emit.right (hx : x ∈ A) (p : ℕ) : Emit A (fun s => x s >>> p) := by
  intro i _
  simp only [BitVec.getLsbD_ushiftRight]
  exact (Wire.bit hx (p+i)).gate

theorem Emit.shiftIn (hx : x ∈ A) (hu : Wire A u) :
    Emit A (fun s => (x s).shiftConcat (u s)) := by
  intro i hi
  simp only [BitVec.getLsbD_shiftConcat,hi,decide_true,Bool.true_and]
  by_cases h : i = 0
  · simp only [h,↓reduceIte]
    exact hu.gate
  · simp only [h,↓reduceIte]
    exact (Wire.bit hx (i-1)).gate

theorem Emit.choose (hu : Wire A u) (hx : x ∈ A) (hy : y ∈ A) :
    Emit A (fun s => if u s then x s else y s) := by
  intro i _
  simp only [apply_ite (fun a : BitVec w => a.getLsbD i)]
  exact .tri hu (Wire.bit hx i) (Wire.bit hy i) (fun b c d => if b then c else d)

theorem Emit.part (hx : x ∈ A) (hy : y ∈ A) (p : ℕ) :
    Emit A (fun s => if (y s).getLsbD p then x s <<< p else 0) := by
  intro i hi
  simp only [apply_ite (fun a : BitVec w => a.getLsbD i),BitVec.getLsbD_shiftLeft]
  exact .two (Wire.bit hy p) (Wire.bit hx (i-p))
    (fun b c => if b then decide (i < w) && !decide (i < p) && c else (0 : BitVec w).getLsbD i)

end PathPrinting.Bits
