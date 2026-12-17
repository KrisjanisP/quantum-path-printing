module

public import PathPrinting.ArborRowSet
public import PathPrinting.BitCarry

@[expose] public section
namespace PathPrinting.Bits.Schedule
open Tile

variable {S : Type} {w : ℕ}

namespace Carry

def init (c : Bool) (k : ℕ) : Schedule w :=
  row (copy 0 :: copy 1 :: lit 0 ::
    flagTap ⟨.const c, .const false, .const false, fun a _ _ => a⟩ :: keep 2 k)

def cell (p : ℕ) (f : Bool → Bool → Bool → Bool) : Cell 6 w :=
  ⟨src 0 p, src 1 p, src 3 0, f⟩

def sumTile (p : ℕ) : Tile w :=
  fun i =>
    if i.val < p then copy 2 i
    else if i.val = p then cell p (fun a b c => a ^^ (b ^^ c))
    else lit 0 i

def step (p k : ℕ) : Schedule w :=
  row (copy 0 :: copy 1 :: sumTile p ::
    flagTap (cell p Bool.atLeastTwo) :: keep 4 k)

end Carry

def carry (w : ℕ) (c : Bool) (k : ℕ) : Schedule w :=
  (Carry.init c k).seq (loop w 1 (fun p => Carry.step p k))

private def carryBank (x y : Word S w) (c : Bool) (R : Bank S w) (p : ℕ) : Bank S w :=
  x :: y :: truncSum x y c p :: flag w (fun s => BitVec.carry p (x s) (y s) c) :: R

private theorem carryInit_runs (x y : Word S w) (c : Bool) (R : Bank S w)
    (hr : R.length ≤ 2) : (Carry.init c R.length).Runs (x :: y :: R) (carryBank x y c R 0) := by
  have hz : truncSum x y c 0 = fun _ => (0 : BitVec w) := by
    funext s
    apply BitVec.eq_of_getLsbD_eq
    intro i
    simp [truncSum, BitVec.getLsbD_setWidth]
  have hf : flag w (fun s => BitVec.carry 0 (x s) (y s) c) =
      flag w (fun _ : S => c) := by simp
  have hk : Places (x :: y :: R) (keep 2 R.length) R :=
    keep_places [x, y] R (by simp; omega)
  unfold Carry.init carryBank
  rw [hz, hf]
  exact row_runs (.cons (copy_writes ⟨by decide, rfl⟩)
    (.cons (copy_writes ⟨by decide, rfl⟩)
      (.cons (lit_writes _ _) (.cons (flagTap_writes (fun _ => rfl)) hk))))

private theorem carryStep_runs (hw : 0 < w) (x y : Word S w) (c : Bool)
    (R : Bank S w) (hr : R.length ≤ 2) (p : ℕ) (hp : p < w) :
    (Carry.step p R.length).Runs (carryBank x y c R p) (carryBank x y c R (p + 1)) := by
  let a := truncSum x y c p
  let b := flag w (fun s => BitVec.carry p (x s) (y s) c)
  let A := carryBank x y c R p
  have hx : From A 0 x := ⟨by decide, rfl⟩
  have hy : From A 1 y := ⟨by decide, rfl⟩
  have ha : From A 2 a := ⟨by decide, rfl⟩
  have hb : From A 3 b := ⟨by decide, rfl⟩
  have hflag (s : S) : (src 3 0).eval (encode 6 A s) = BitVec.carry p (x s) (y s) c :=
    flag_src hw hb s
  have hs : Writes (Carry.sumTile p) A (truncSum x y c (p + 1)) := by
    intro s i
    by_cases hi : i.val < p
    · have hnext : i.val < p + 1 := by omega
      simpa [Carry.sumTile, hi, a, truncSum, BitVec.getLsbD_setWidth, i.isLt, hnext] using
        copy_writes ha s i
    · by_cases he : i.val = p
      · simp only [Carry.sumTile, he, Nat.lt_irrefl, ↓reduceIte, Carry.cell, Cell.eval, src_eval hx,
          src_eval hy, hflag, truncSum, BitVec.getLsbD_setWidth, hp, Nat.lt_succ_self,
          decide_true, Bool.true_and]
        exact (BitVec.getLsbD_add_add_bool hp _ _ _).symm
      · have hnext : ¬ i.val < p + 1 := by omega
        simp [Carry.sumTile, hi, he, lit, Cell.eval, Tap.eval, truncSum, BitVec.getLsbD_setWidth, hnext]
  have hc (s : S) : (Carry.cell p Bool.atLeastTwo).eval (encode 6 A s) =
      BitVec.carry (p + 1) (x s) (y s) c := by
    simp only [Carry.cell, Cell.eval, src_eval hx, src_eval hy, hflag, BitVec.carry_succ]
  have hk : Places A (keep 4 R.length) R :=
    keep_places [x, y, a, b] R (by simp; omega)
  exact row_runs (.cons (copy_writes hx) (.cons (copy_writes hy)
    (.cons hs (.cons (flagTap_writes hc) hk))))

theorem carry_runs (hw : 0 < w) (x y : Word S w) (c : Bool) (R : Bank S w)
    (hr : R.length ≤ 2) :
    (carry w c R.length).Runs (x :: y :: R)
      (x :: y :: truncSum x y c w :: flag w (fun s => BitVec.carry w (x s) (y s) c) :: R) :=
  (carryInit_runs x y c R hr).seq
    (loop_runs w 1 (fun p => Carry.step p R.length) (carryBank x y c R)
      (fun p hp => ⟨rfl, carryStep_runs hw x y c R hr p hp⟩))

end PathPrinting.Bits.Schedule
