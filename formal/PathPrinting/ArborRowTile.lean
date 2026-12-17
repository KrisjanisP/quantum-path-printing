module

public import PathPrinting.BitAssembly

@[expose] public section
namespace PathPrinting.Bits

abbrev Tile (w : ℕ) := Fin w → Cell 6 w

namespace Tile

variable {S : Type} {w j k : ℕ} {A : Bank S w}
  {x y : Word S w} {u : S → Bool} {t : Tap 6 w} {c : Cell 6 w}

def From (A : Bank S w) (j : ℕ) (x : Word S w) :=
  j < 6 ∧ A[j]? = some x

def Writes (g : Tile w) (A : Bank S w) (x : Word S w) :=
  ∀ (s : S) (i : Fin w), (g i).eval (encode 6 A s) = (x s).getLsbD i.val

def src {w : ℕ} (j i : ℕ) : Tap 6 w :=
  if hj : j < 6 then
    if hi : i < w then .read (⟨j, hj⟩, ⟨i, hi⟩) else .const false
  else .const false

theorem src_eval (h : From A j x) (i : ℕ) (s : S) :
    (src j i).eval (encode 6 A s) = (x s).getLsbD i := by
  by_cases hi : i < w
  · obtain ⟨ha, he⟩ := List.getElem_of_getElem? h.2
    simpa [src, h.1, hi, Tap.eval, he] using (encode_at h.1 ha ⟨i, hi⟩ s)
  · simp [src, h.1, hi, Tap.eval, BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_lt hi)]

def copy {w : ℕ} (j : ℕ) : Tile w :=
  fun i => ⟨src j i.val, .const false, .const false, fun a _ _ => a⟩

def lit (v : BitVec w) : Tile w :=
  fun i => ⟨.const (v.getLsbD i.val), .const false, .const false, fun a _ _ => a⟩

def inv {w : ℕ} (j : ℕ) : Tile w :=
  fun i => ⟨src j i.val, .const false, .const false, fun a _ _ => !a⟩

def left {w : ℕ} (j p : ℕ) : Tile w :=
  fun i => ⟨src j (i.val - p), .const false, .const false,
    fun a _ _ => !decide (i.val < p) && a⟩

def right {w : ℕ} (j p : ℕ) : Tile w :=
  fun i => ⟨src j (p + i.val), .const false, .const false, fun a _ _ => a⟩

def part {w : ℕ} (j k p : ℕ) : Tile w :=
  fun i => ⟨src k p, src j (i.val - p), .const false,
    fun a b _ => if a then !decide (i.val < p) && b else false⟩

def shiftIn {w : ℕ} (j : ℕ) (t : Tap 6 w) : Tile w :=
  fun i => ⟨if i.val = 0 then t else src j (i.val - 1), .const false, .const false,
    fun a _ _ => a⟩

def choose {w : ℕ} (t : Tap 6 w) (j k : ℕ) : Tile w :=
  fun i => ⟨t, src j i.val, src k i.val, fun a b c => if a then b else c⟩

def flagTap {w : ℕ} (c : Cell 6 w) : Tile w :=
  fun i => if i.val = 0 then c else
    ⟨.const false, .const false, .const false, fun _ _ _ => false⟩

theorem copy_writes (h : From A j x) : Writes (copy j) A x :=
  fun s i => src_eval h i.val s

theorem lit_writes (A : Bank S w) (v : BitVec w) : Writes (lit v) A (fun _ => v) :=
  fun _ _ => rfl

theorem inv_writes (h : From A j x) : Writes (inv j) A (fun s => ~~~(x s)) := by
  intro s i
  simp only [inv, Cell.eval, src_eval h, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]

theorem left_writes (h : From A j x) (p : ℕ) :
    Writes (left j p) A (fun s => x s <<< p) := by
  intro s i
  simp only [left, Cell.eval, src_eval h, BitVec.getLsbD_shiftLeft, i.isLt, decide_true,
    Bool.true_and]

theorem right_writes (h : From A j x) (p : ℕ) :
    Writes (right j p) A (fun s => x s >>> p) := by
  intro s i
  simp only [right, Cell.eval, src_eval h, BitVec.getLsbD_ushiftRight]

theorem part_writes (hx : From A j x) (hy : From A k y) (p : ℕ) :
    Writes (part j k p) A (fun s => if (y s).getLsbD p then x s <<< p else 0) := by
  intro s i
  simp only [part, Cell.eval, src_eval hx, src_eval hy, apply_ite (fun a : BitVec w =>
    a.getLsbD i.val), BitVec.getLsbD_shiftLeft, i.isLt, decide_true, Bool.true_and,
    BitVec.ofNat_eq_ofNat, BitVec.getLsbD_zero]

theorem shiftIn_writes (h : From A j x) (ht : ∀ s, t.eval (encode 6 A s) = u s) :
    Writes (shiftIn j t) A (fun s => (x s).shiftConcat (u s)) := by
  intro s i
  simp only [shiftIn, Cell.eval, BitVec.getLsbD_shiftConcat, i.isLt, decide_true, Bool.true_and]
  by_cases hi : i.val = 0
  · simpa only [hi, ↓reduceIte] using ht s
  · simpa only [hi, ↓reduceIte] using src_eval h (i.val - 1) s

theorem choose_writes (ht : ∀ s, t.eval (encode 6 A s) = u s)
    (hx : From A j x) (hy : From A k y) :
    Writes (choose t j k) A (fun s => if u s then x s else y s) := by
  intro s i
  simp only [choose, Cell.eval, ht, src_eval hx, src_eval hy,
    apply_ite (fun a : BitVec w => a.getLsbD i.val)]

theorem flagTap_writes (hc : ∀ s, c.eval (encode 6 A s) = u s) :
    Writes (flagTap c) A (Bits.flag w u) := by
  intro s i
  simp only [Bits.flag, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofBool, i.isLt,
    decide_true, Bool.true_and]
  by_cases hi : i.val = 0
  · simpa only [flagTap, hi, ↓reduceIte, decide_true, Bool.true_and] using hc s
  · simp only [flagTap, hi, ↓reduceIte, Cell.eval, decide_false, Bool.false_and]

end Tile
end PathPrinting.Bits
