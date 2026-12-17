module

public import PathPrinting.ArborRead
public import PathPrinting.NumberedMasks

@[expose] public section
namespace PathPrinting.Forest.Arbor

open Hash SeedWalk

/-- Use the input names directly, in the same low/high order as `pairNumber`. -/
def stepEdgeLabel {N : ℕ} (e : Sym2 (Fin N)) : Bits (hashBits N) :=
  let xy := sortedEnds e
  let w := 2^Nat.clog 2 N
  edgeInput N ⟨xy.1.val+w*xy.2.val,by
    have hn : N ≤ w := Nat.le_pow_clog (by decide) N
    change xy.1.val+w*xy.2.val < 2^(2*Nat.clog 2 N)
    rw [two_mul,pow_add]
    change xy.1.val+w*xy.2.val < w*w
    calc
      _ < w+w*xy.2.val := Nat.add_lt_add_right (xy.1.isLt.trans_le hn) _
      _ = w*(xy.2.val+1) := by rw [Nat.mul_succ,Nat.add_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt (xy.2.isLt.trans_le hn))⟩

private theorem rank_cast {n m : ℕ} (h : n = m) (x : Bits (hashBits n)) :
    (Forest.ranks (hashBits m) (cast (congrArg (fun j => Bits (hashBits j)) h) x)).val =
      (Forest.ranks (hashBits n) x).val := by
  cases h
  rfl

theorem stepEdgeLabel_eq {N : ℕ} (e : Sym2 (Fin N)) :
    stepEdgeLabel e =
      cast (congrArg (fun n => Bits (hashBits n)) (Fintype.card_fin N))
        (edgeLabels (Fin N) (hashBits (Fintype.card (Fin N))) (by unfold hashBits; omega) e) := by
  apply (Forest.ranks _).injective
  apply Fin.ext
  rw [rank_cast (Fintype.card_fin N)]
  refine Sym2.inductionOn e fun x y => ?_
  rw [edgeLabels_rank]
  simp only [vertexNumber_fin,Fintype.card_fin,stepEdgeLabel,edgeInput,padNumber_rank]
  change (if x ≤ y then (x,y) else (y,x)).1.val +
    2^Nat.clog 2 N * (if x ≤ y then (x,y) else (y,x)).2.val =
      min x.val y.val + 2^Nat.clog 2 N * max x.val y.val
  by_cases h : x ≤ y
  · have hv : x.val ≤ y.val := h
    simp only [ite_eq_left h,min_eq_left hv,max_eq_right hv]
  · have hv : y.val ≤ x.val := Nat.le_of_not_ge h
    simp only [ite_eq_right h,min_eq_right hv,max_eq_left hv]

/-- Check row marks using only numerical dimensions and the supplied packing. -/
def stepBlockBits {n a : ℕ} (p : CutPacking n) (T : ℕ) (z : CurrentPair n a)
    (A : Fin (listSize n (a+3)) → ℕ) (i : ℕ) (e : Bits (hashBits n)) : Bool :=
  let B := startLog n (a+3) T
  let j := baseLog n
  let limit := 2^hashBits n
  (List.finRange (listSize n (a+3))).any fun k =>
    decide ((Forest.ranks _ (Hash.hash (seeds p z.1 k) e)).val <
      limit / Forest.scale B j (CutPlan.lastActive i (A k)))

def stepMarkBits {n a : ℕ} (p : CutPacking n) (T : ℕ) (z : CurrentPair n a)
    (A : Fin (listSize n (a+3)) → ℕ) (i : ℕ) (m : Mark (listSize n (a+3)))
    (e : Bits (hashBits n)) : Bool :=
  let limit := 2^hashBits n / Forest.scale (startLog n (a+3) T) (baseLog n) (i+1)
  let test (k : Fin (listSize n (a+3))) :=
    decide ((Forest.ranks _ (Hash.hash (seeds p z.1 k) e)).val < limit)
  match m with
  | .escape j => stepBlockBits p T z A j e
  | .one j => test j
  | .batch disabled =>
      (List.finRange (listSize n (a+3))).any fun k => decide (k ∉ disabled) && test k

def stepBlock {N : ℕ} (b : Setup (Fin N)) {a : ℕ} (T : ℕ) (z : Symbol (Fin N) a)
    (A : Dates (Fin N) a) (i : ℕ) (e : Sym2 (Fin N)) : Bool :=
  let h := Fintype.card_fin N
  stepBlockBits (a := a) (cast (congrArg CutPacking h) b.e) T
    (cast (congrArg (fun n => CurrentPair n a) h) z)
    (cast (congrArg (fun n => Fin (listSize n (a+3)) → ℕ) h) A) i (stepEdgeLabel e)

def stepMark {N : ℕ} (b : Setup (Fin N)) {a : ℕ} (u : Site (Fin N) a)
    (m : Mark (rows (Fin N) a)) (e : Sym2 (Fin N)) : Bool :=
  let h := Fintype.card_fin N
  stepMarkBits (a := a) (cast (congrArg CutPacking h) b.e) u.T
    (cast (congrArg (fun n => CurrentPair n a) h) u.z)
    (cast (congrArg (fun n => Fin (listSize n (a+3)) → ℕ) h) u.A) u.i
    (cast (congrArg (fun n => Mark (listSize n (a+3))) h) m) (stepEdgeLabel e)

private theorem stepBlockBits_cast {n n' a : ℕ} (h : n = n') (p : CutPacking n)
    (T : ℕ) (z : CurrentPair n a) (A : Fin (listSize n (a+3)) → ℕ) (i : ℕ)
    (e : Bits (hashBits n)) :
    stepBlockBits (a := a) (cast (congrArg CutPacking h) p) T
      (cast (congrArg (fun j => CurrentPair j a) h) z)
      (cast (congrArg (fun j => Fin (listSize j (a+3)) → ℕ) h) A) i
      (cast (congrArg (fun j => Bits (hashBits j)) h) e) =
        stepBlockBits p T z A i e := by
  cases h
  rfl

private theorem stepMarkBits_cast {n n' a : ℕ} (h : n = n') (p : CutPacking n)
    (T : ℕ) (z : CurrentPair n a) (A : Fin (listSize n (a+3)) → ℕ) (i : ℕ)
    (m : Mark (listSize n (a+3))) (e : Bits (hashBits n)) :
    stepMarkBits (a := a) (cast (congrArg CutPacking h) p) T
      (cast (congrArg (fun j => CurrentPair j a) h) z)
      (cast (congrArg (fun j => Fin (listSize j (a+3)) → ℕ) h) A) i
      (cast (congrArg (fun j => Mark (listSize j (a+3))) h) m)
      (cast (congrArg (fun j => Bits (hashBits j)) h) e) =
        stepMarkBits p T z A i m e := by
  cases h
  rfl

theorem stepBlock_eq {N : ℕ} (b : Setup (Fin N)) {a : ℕ} (T : ℕ) (z : Symbol (Fin N) a)
    (A : Dates (Fin N) a) (i : ℕ) (e : Sym2 (Fin N)) :
    stepBlock b T z A i e = checkBlock b T z A i e := by
  rw [stepBlock,stepEdgeLabel_eq,stepBlockBits_cast (Fintype.card_fin N)]
  rfl

theorem stepMark_eq {N : ℕ} (b : Setup (Fin N)) {a : ℕ} (u : Site (Fin N) a)
    (m : Mark (rows (Fin N) a)) (e : Sym2 (Fin N)) :
    stepMark b u m e = checkMark b u m e := by
  rw [stepMark,stepEdgeLabel_eq,stepMarkBits_cast (Fintype.card_fin N)]
  cases m <;> rfl

end PathPrinting.Forest.Arbor
