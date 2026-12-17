module

public import PathPrinting.NumberedMasks
public import PathPrinting.FieldCodec
public import PathPrinting.PairDigits

@[expose] public section
namespace PathPrinting.Forest

open SeedWalk Hash FieldCodec

/-- Every scale uses the same layout. In particular a level occupies
`3*baseLog n` bits even if the current cut depth is small. -/
def cutWidth (n a : ℕ) :=
  1 + (cutDigits n a + (listSize n (a+5) * (3*baseLog n) + (1 + 2*Nat.clog 2 n)))

def tagWidth (n : ℕ) :=
  let r := Direction.width n
  (1 + Nat.clog 2 n) + (1 + (((2*r-1)+r) + (r + ((r+1) + (1 + (r + (1+r)))))))

def maskWidth (n a : ℕ) := cutWidth n a + tagWidth n

def cutCodec {n a T : ℕ} (ht : T ≤ 8*n) (ha : a+22 ≤ Nat.clog 2 n) :
    FieldCodec (CutFields n (a+5) T) (cutWidth n a) :=
  let j := baseLog n
  let L := listSize n (a+5)
  let m := (startLog n (a+5) T+j-1)/j
  let w := ofEquiv (tapeDigits (halfSeed n) (spacing (2^j)) L)
  let levels := (bounded (m+1) (3*j) (Nat.succ_pos _)
    (CutPlan.levels_width n T (a+5) ht (by omega)).1).many L
  let edge := bounded (2^(2*Nat.clog 2 n)) (2*Nat.clog 2 n) (by positivity) le_rfl
  (w.pair (levels.pair edge.opt)).opt

def tagCodec (n : ℕ) : FieldCodec (TagFields n) (tagWidth n) :=
  let u := Nat.clog 2 n
  let r := Direction.width n
  let id := bounded (2^u) u (by positivity) le_rfl
  let seed := (ofEquiv (boolWord (2*r-1))).pair (ofEquiv (boolWord r))
  let exponent := bounded (r+1) r (Nat.succ_pos _) Nat.lt_two_pow_self
  let limit := bounded (2^r+1) (r+1) (Nat.succ_pos _) (by
    rw [pow_succ]
    have : 0 < 2^r := by positivity
    omega)
  let rank := bounded (2^r) r (by positivity) le_rfl
  id.opt.pair (seed.pair (exponent.pair (limit.pair (rank.pair rank.opt).opt))).opt

def maskCodec {n a T : ℕ} (ht : T ≤ 8*n) (ha : a+22 ≤ Nat.clog 2 n) :
    FieldCodec (MaskFields n (a+5) T) (maskWidth n a) :=
  (cutCodec ht ha).pair (tagCodec n)

theorem maskCodec_roundtrip {n a T : ℕ} (ht : T ≤ 8*n) (ha : a+22 ≤ Nat.clog 2 n)
    (f : MaskFields n (a+5) T) :
    (maskCodec ht ha).get ((maskCodec ht ha).put f) = f :=
  (maskCodec ht ha).get_put f

theorem maskWidth_le {V : Type} [Fintype V] {G : SimpleGraph V} {s t : V}
    (p : G.Walk s t) {a : ℕ} (ha : a+22 ≤ Nat.clog 2 (Fintype.card V)) :
    let n := Fintype.card V
    maskWidth n a ≤ accessWidth (a+5) * Nat.clog 2 n := by
  intro n
  have hu : 1 ≤ Nat.clog 2 n := by dsimp [n]; omega
  have hc : cutDigits n a ≤ tapeWidth (a+5) * Nat.clog 2 n :=
    (Nat.le_add_right _ (tagDigits n a)).trans (pairWidth_le p ha)
  have hL := (CutPlan.levels_width n 0 (a+5) (Nat.zero_le _) (by dsimp [n]; omega)).2
  have htag : tagWidth n ≤ 80*Nat.clog 2 n := by
    dsimp only [tagWidth,Direction.width]
    omega
  unfold maskWidth cutWidth accessWidth CutPlan.policyWidth
  rw [Nat.add_mul,Nat.add_mul,Nat.add_mul]
  omega

end PathPrinting.Forest
