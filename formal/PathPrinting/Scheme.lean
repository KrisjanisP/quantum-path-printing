module

public import PathPrinting.EdgeCodes
public import PathPrinting.CutBase
public import PathPrinting.ListLength

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

open SimpleGraph SeedWalk

def listSize (n a : ℕ) := SeedWalk.count n (baseLog n) a
def startLog (n a T : ℕ) := Nat.clog 2 (16 * listSize n a * T)
def hashBits (n : ℕ) := 4 * Nat.clog 2 n
def halfSeed (n : ℕ) := 6 * Nat.clog 2 n

lemma listSize_le (n a : ℕ) (hn : a+17 ≤ Nat.clog 2 n) :
    listSize n a ≤ (Nat.clog 2 n)^2 := by
  have hj := (baseLog_spec n (by omega)).1
  have hdiv : (Nat.clog 2 n + baseLog n - 1) / baseLog n ≤ Nat.clog 2 n := by
    apply Nat.lt_succ_iff.mp
    apply (Nat.div_lt_iff_lt_mul hj).2
    have h := Nat.mul_le_mul_left (Nat.clog 2 n) hj
    rw [Nat.succ_mul]
    omega
  unfold listSize SeedWalk.count
  apply (Nat.add_le_add_left (Nat.mul_le_mul_left (a+7) hdiv) 10).trans
  nlinarith

variable {V : Type} [Fintype V] {G : SimpleGraph V} {s t : V}

/-- T is the upper estimate H_* of the distance, not the distance
itself. The rank and edge encoding are fixed before sampling. -/
def scheme (p : G.Walk s t) (T a : ℕ) : CutPlan G :=
  let n := Fintype.card V
  let j := baseLog n
  let b := startLog n a T
  { source := s, target := t, route := p
    r := hashBits n, N := 2^j, L := listSize n a, m := (b+j-1)/j
    h := scale b j
    label := edgeLabels V _ (by unfold hashBits; dsimp [n]; omega)
    rank := ranks _ }

theorem scheme_spec (hG : G.IsAcyclic) (p : G.Walk s t) (hp : p.IsPath) (T a : ℕ)
    (hl : p.length ≤ T) (hu : T ≤ 8*p.length) (hn : a+17 ≤ Nat.clog 2 (Fintype.card V)) :
    let Q := scheme p T a
    Q.Valid ∧ Q.h Q.m = 1 ∧ (∀ i, Q.h (i+1) = max 1 (Q.h i / Q.N)) := by
  let n := Fintype.card V
  let j := baseLog n
  let b := startLog n a T
  change a+17 ≤ Nat.clog 2 n at hn
  obtain ⟨hj,hmin,_⟩ := baseLog_spec n (by omega)
  have hb : b ≤ hashBits n :=
    start_bound n T (listSize n a) (by omega)
      (hu.trans (Nat.mul_le_mul_left _ hp.length_lt.le)) (listSize_le n a hn)
  have hd := depth_guard (Nat.clog 2 n) b (2^j) (by omega) hb hmin
  obtain ⟨hs,hdv,hr,hdc,hend⟩ := scale_spec b j (hashBits n) hj hb
  refine ⟨⟨hG,hp,?_,?_,?_,scale_depth _ _ hj hd,fun i _ => hdv i,fun i _ => hdc i,?_⟩,
    hend,hr⟩
  · change 0 < 4 * Nat.clog 2 n
    omega
  · exact Nat.one_lt_pow (by omega : j ≠ 0) (by decide : 1 < 2)
  · change 0 < 10 + _
    omega
  · change 16 * listSize n a * p.length ≤ scale b j 0
    rw [hs]
    exact (Nat.mul_le_mul_left _ hl).trans (Nat.le_pow_clog (by decide) _)

theorem scheme_bits (p : G.Walk s t) (T a : ℕ) (hn : a+17 ≤ Nat.clog 2 (Fintype.card V)) :
    let Q := scheme p T a
    let n := Fintype.card V
    2 * halfSeed n + 4 * spacing Q.N * Q.L ≤
      (12 + 4800000*(10+2*(a+7))) * Nat.clog 2 n := by
  obtain ⟨hj,_,hu⟩ := baseLog_spec (Fintype.card V) (by omega)
  have h := count_bits _ _ a hj hu
  dsimp only
  rw [add_mul]
  exact Nat.add_le_add (by unfold halfSeed; omega) h

end PathPrinting.Forest
