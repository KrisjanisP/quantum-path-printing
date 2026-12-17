module

public import PathPrinting.SerialHash
public import PathPrinting.HashThreshold
public import PathPrinting.ReversibleOrder

@[expose] public section
namespace PathPrinting.Hash
variable {r : ℕ}

/-- A shifted view of the XOR target, extended by one high zero so
the comparison constant can include `2^r` itself. -/
def window (x : Bits r) (j w : ℕ) : Fin (2^(r+1)) :=
  ⟨(numeral r x).val / (2^j * 2^w), lt_of_le_of_lt (Nat.div_le_self _ _)
    ((numeral r x).isLt.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))⟩

theorem window_tap (x : Bits r) (j w i : ℕ) :
    (window x j w).val.testBit i =
      if h : j+w+i < r then decide (x ⟨j+w+i,h⟩ ≠ 0) else false := by
  rw [window,bucket_bit]
  split
  · exact numeral_testBit _ _ ⟨_,by assumption⟩
  · exact Nat.testBit_lt_two_pow ((numeral r x).isLt.trans_le
      (Nat.pow_le_pow_right (by decide) (by omega)))

/-- The two scratch banks returned are the hash target and the
borrow chain. The last field counts both hash passes and the comparator. -/
def probe (s : Seed r) (x : Bits r) (j w : ℕ) (limit : Fin (2^r+1)) (b : Bool) :=
  let g := gates r
  let c := Ripple.program (r+1) (Ripple.borrow limit)
  let y := run g s x 0
  let t := c.run (Ripple.blank (window y j w) b)
  (run g.reverse s x y,t.2.1,t.2.2,g.length + c.length + g.reverse.length)

def probeCost (r : ℕ) := 2*(r*(r+1)) + (2*(r+1)+1)

theorem probe_eq (s : Seed r) (x : Bits r) (j w : ℕ) (limit : Fin (2^r+1)) (b : Bool) :
    probe s x j w limit b =
      (0,fun _ => false,b ^^ decide ((numeral r (hash s x)).val / (2^j * 2^w) < limit.val),
        probeCost r) := by
  have hl : limit.val < 2^(r+1) := by
    rw [pow_succ]
    have : 0 < 2^r := Nat.pow_pos (by decide)
    omega
  dsimp only [probe]
  rw [run_reverse,Ripple.compare_run hl,run_gates,zero_add,List.length_reverse,
    gates_length,Ripple.program_length]
  simp only [Ripple.blank,window,probeCost]
  rw [show r*(r+1) + (2*(r+1)+1) + r*(r+1) = 2*(r*(r+1)) + (2*(r+1)+1) by omega]
  rfl

def below (s : Seed r) (x : Bits r) (j w : ℕ) (limit : Fin (2^r+1)) : Bool :=
  (probe s x j w limit false).2.2.1

theorem below_eq (s : Seed r) (x : Bits r) (j w : ℕ) (limit : Fin (2^r+1)) :
    below s x j w limit =
      decide ((numeral r (hash s x)).val / (2^j * 2^w) < limit.val) := by
  simp [below,probe_eq]

def hit (s : Seed r) (x : Bits r) (k : ℕ) : Bool :=
  below s x 0 0 ⟨2^r / 2^k, Nat.lt_succ_of_le (Nat.div_le_self _ _)⟩

theorem hit_eq (s : Seed r) (x : Bits r) (k : ℕ) :
    hit s x k = decide ((numeral r (hash s x)).val < 2^r / 2^k) := by
  simp [hit,below_eq]

theorem hit_iff (s : Seed r) (x : Bits r) {k : ℕ} (hk : k ≤ r) :
    hit s x k = true ↔ ∀ i : Fin r, r-k ≤ i.val → hash s x i = 0 := by
  rw [hit_eq,decide_eq_true_eq,high_clear _ hk]

def matchesBucket (s : Seed r) (x : Bits r) (j w : ℕ) (k : Fin (2^r)) : Bool :=
  below s x j w k.succ && !(below s x j w k.castSucc)

theorem matchesBucket_eq (s : Seed r) (x : Bits r) (j w : ℕ) (k : Fin (2^r)) :
    matchesBucket s x j w k =
      decide ((numeral r (hash s x)).val / (2^j * 2^w) = k.val) := by
  apply Bool.eq_iff_iff.mpr
  simp only [matchesBucket,below_eq,Bool.and_eq_true,decide_eq_true_eq,
    Bool.not_eq_true',decide_eq_false_iff_not,Fin.val_succ,Fin.val_castSucc]
  omega

end PathPrinting.Hash
