module

public import PathPrinting.HashProbe
public import PathPrinting.SeedStream
public import PathPrinting.MaskCodec
public import PathPrinting.PrepareWidth
public import PathPrinting.WordStep

@[expose] public section
namespace PathPrinting.Forest

open Hash SeedWalk
variable {n a T : ℕ}

/-- Every visit uses the current torus point and its saved threshold.
The backwards pass executes the same tests and restores the torus. -/
def cutScan (hu : 0 < Nat.clog 2 n) (w : Coins (halfSeed n) (spacing (2^baseLog n))
    (listSize n a)) (level : Fin (listSize n a) → ℕ) (p : PairWord n) (b : Bool) :=
  let e := (tapeLayouts n hu).1
  let step := Ladder.strideStep (halfSeed n) (spacing (2^baseLog n))
  SeedWalk.Stream.collect step w.2 (fun i z => Hash.hit (e z).1 (edgeInput n p) (level i)) w.1 b

theorem cutScan_eq (hu : 0 < Nat.clog 2 n) (w : Coins (halfSeed n) (spacing (2^baseLog n))
    (listSize n a)) (level : Fin (listSize n a) → ℕ) (p : PairWord n) (b : Bool) :
    cutScan hu w level p b =
      ((w.1,fun _ => false),b ^^ (List.finRange (listSize n a)).any (fun i =>
        decide (hashValue (seeds (tapeLayouts n hu).1 w i) (edgeInput n p) <
          2^hashBits n / 2^level i))) := by
  simp only [cutScan,Ladder.strideStep_eq,SeedWalk.Stream.collect_eq,Hash.hit_eq,seeds,hashValue]
  rfl

def CutFields.scan (hu : 0 < Nat.clog 2 n) (f : CutFields n a T) (x y : IdWord n) : Bool :=
  match f with
  | none => true
  | some (w,L,skip) =>
    let p := sortedId n x y
    let r := cutScan hu w (fun i => startLog n a T - baseLog n * (L i).val) p false
    !r.2 && decide (some p ≠ skip)

theorem CutFields.scan_eq (hu : 0 < Nat.clog 2 n) (f : CutFields n a T) (x y : IdWord n) :
    scan hu f x y = keep hu f x y := by
  rcases f with _ | ⟨w,L,b⟩
  · rfl
  simp only [scan,keep,cutScan_eq,scale,Bool.false_xor]
  rfl

/-- The shift amount is the sum of two classical exponents, the
bucket exponent and the common log-capacity. -/
def TagFields.scan (n : ℕ) (f : TagFields n) (w : ℕ) (x : IdWord n) : Bool :=
  match f with
  | (none, none) => false
  | (some v, none) => decide (x = v)
  | (_, some (s,j,limit,mode)) =>
    match mode with
    | none => Hash.below s (vertexInput n x) j w limit
    | some (bucket,avoid) =>
      matchesBucket s (vertexInput n x) j w bucket &&
        decide (some x.val ≠ avoid.map Fin.val ∧ x.val < limit.val)

theorem TagFields.scan_eq (n : ℕ) (f : TagFields n) (w : ℕ) (x : IdWord n) :
    scan n f w x = mark n f (2^w) x := by
  rcases f with ⟨v,_ | ⟨s,j,limit,_ | ⟨bucket,avoid⟩⟩⟩
  · cases v <;> rfl
  · simp only [scan,mark,Hash.below_eq,hashValue]
    rfl
  · apply Bool.eq_iff_iff.mpr
    simp only [scan,mark,matchesBucket_eq,Bool.and_eq_true,decide_eq_true_eq]
    rfl

def maskKeep (ht : T ≤ 8*n) (ha : a+22 ≤ Nat.clog 2 n) (d : Fin (maskWidth n a) → Bool) :=
  CutFields.scan (n := n) (by omega) ((maskCodec ht ha).get d).1

def maskMark (ht : T ≤ 8*n) (ha : a+22 ≤ Nat.clog 2 n) (d : Fin (maskWidth n a) → Bool)
    (w : ℕ) :=
  TagFields.scan n ((maskCodec ht ha).get d).2 w

/-- Length of the two test passes and the OR circuit, excluding torus
moves, sorting endpoints and checking the optional skipped pair. -/
def cutProbeCost (n a : ℕ) :=
  let L := listSize n (a+5)
  2*L*probeCost (hashBits n) + (Ripple.program L Ripple.nonzero).length

theorem cutProbeCost_le (n a : ℕ) (ha : a+22 ≤ Nat.clog 2 n) :
    let u := Nat.clog 2 n
    cutProbeCost n a ≤ 110*(a+22)*u^3 := by
  intro u
  have hu : 1 ≤ u := by unfold u; omega
  let L := listSize n (a+5)
  have hL : L ≤ (a+22)*u := listSize_linear n (a+2) ha
  have hc : probeCost (hashBits n) ≤ 51*u^2 := by
    change 2*(4*u*(4*u+1)) + (2*(4*u+1)+1) ≤ _
    nlinarith
  have ht : 1 ≤ (a+22)*u := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have ht' : (a+22)*u ≤ (a+22)*u*u^2 := Nat.le_mul_of_pos_right _ (by positivity)
  rw [cutProbeCost,Ripple.program_length]
  change 2*L*probeCost (hashBits n) + (2*L+1) ≤ _
  nlinarith [Nat.mul_le_mul hL hc]

/-- Reserve a full ladder for every command in both passes, including
lazy moves and the final post-observation block. This counts only the
ladder, hash, threshold and OR primitives. -/
def cutScanCost (n a : ℕ) :=
  cutProbeCost n a + 2 * listSize n (a+5) * spacing (2^baseLog n) *
    (Ladder.gates (halfSeed n)).length

theorem cutScanCost_le {V : Type} [Fintype V] {G : SimpleGraph V} {s t : V} (p : G.Walk s t)
    (ha : a+22 ≤ Nat.clog 2 (Fintype.card V)) :
    let N := Fintype.card V
    let u := Nat.clog 2 N
    cutScanCost N a ≤ 110*(a+22)*u^3 + 9*tapeWidth (a+5)*u^2 := by
  intro N u
  refine Nat.add_le_add (cutProbeCost_le N a ha) ?_
  have hc : 4*spacing (2^baseLog N)*listSize N (a+5) ≤ tapeWidth (a+5)*u :=
    (Nat.le_add_left _ (2*halfSeed N)).trans
      ((Nat.le_add_right (cutDigits N a) (tagDigits N a)).trans (pairWidth_le p ha))
  rw [Ladder.gates_length]
  change 2 * listSize N (a+5) * spacing (2^baseLog N) * (3*(6*u)) ≤ _
  nlinarith [Nat.mul_le_mul_right u hc]

end PathPrinting.Forest
