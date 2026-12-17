module

public import PathPrinting.ArborView
public import PathPrinting.StampScan

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor
open SimpleGraph CutPlan SeedWalk

variable {V : Type}

private theorem scan_eq_reject {G : SimpleGraph V} (Q : CutPlan G) (σ : Q.Seeds)
    (hm : ∀ i j, i ≤ j → ∀ k e, Q.hit σ i k e → Q.hit σ j k e)
    (A : Q.Stamps) (i : ℕ) (u : Sym2 V) :
    ((List.finRange Q.L).any fun k =>
      decide ((Q.rank (Hash.hash (σ k) (Q.label u))).val <
        2^Q.r / Q.h (lastActive i (A k)))) = Q.reject σ A u i := by
  apply Bool.eq_iff_iff.mpr
  rw [reject_last Q σ hm]
  simp [hit, bucket, Hash.threshold]

private theorem rank_eq_singleHit {G : SimpleGraph V} (Q : CutPlan G) (σ : Q.Seeds)
    (i : ℕ) (k : Fin Q.L) (e : Sym2 V) :
    decide ((Q.rank (Hash.hash (σ k) (Q.label e))).val < 2^Q.r / Q.h i) =
      Q.singleHit σ i k e := by
  apply Bool.eq_iff_iff.mpr
  simp [singleHit, hit, bucket, Hash.threshold]

private theorem scan_eq_combinedHit {G : SimpleGraph V} (Q : CutPlan G) (σ : Q.Seeds)
    (i : ℕ) (disabled : Finset (Fin Q.L)) (e : Sym2 V) :
    ((List.finRange Q.L).any fun k => decide (k ∉ disabled) &&
      decide ((Q.rank (Hash.hash (σ k) (Q.label e))).val < 2^Q.r / Q.h i)) =
      Q.combinedHit σ i disabled e := by
  classical
  apply Bool.eq_iff_iff.mpr
  simp [combinedHit, cuts, hit, bucket, Hash.threshold]

variable [Fintype V]

/-- Check ancestor rejection by testing each row at its last active level. -/
def checkBlock (b : Setup V) {a : ℕ} (T : ℕ) (z : Symbol V a) (A : Dates V a)
    (i : ℕ) (u : Sym2 V) : Bool :=
  let Q := shape b.s T a
  (List.finRange Q.L).any fun k =>
    decide ((Q.rank (Hash.hash (seeds b.e z.1 k) (Q.label u))).val <
      2^Q.r / Q.h (lastActive i (A k)))

theorem checkBlock_eq (b : Setup V) {a : ℕ} (T : ℕ) (z : Symbol V a) (A : Dates V a)
    (i : ℕ) (u : Sym2 V) : checkBlock b T z A i u = block b T z A i u := by
  exact scan_eq_reject (shape b.s T a) (seeds b.e z.1) (fun _ _ h =>
    scheme_hit_mono (.nil : (⊥ : SimpleGraph V).Walk b.s b.s) T (a+3) (seeds b.e z.1) h) A i u

/-- Test the mark on a supplied edge without querying adjacency. -/
def checkMark (b : Setup V) {a : ℕ} (u : Site V a) (m : Mark (rows V a))
    (e : Sym2 V) : Bool :=
  let Q := shape b.s u.T a
  let test (k : Fin (rows V a)) :=
    decide ((Q.rank (Hash.hash (seeds b.e u.z.1 k) (Q.label e))).val < 2^Q.r / Q.h (u.i+1))
  match m with
  | .escape j => checkBlock b u.T u.z u.A j e
  | .one j => test j
  | .batch disabled =>
      (List.finRange (rows V a)).any fun k => decide (k ∉ disabled) && test k

theorem checkMark_eq (b : Setup V) {a : ℕ} (u : Site V a) (m : Mark (rows V a))
    {G : SimpleGraph V} {x y : V} (he : G.Adj x y) :
    checkMark b u m s(x,y) = target b G u m s(x,y) := by
  cases m with
  | escape j =>
      apply Bool.eq_iff_iff.mpr
      simp [checkMark, checkBlock_eq, target, view, outside, he]
  | one j => exact rank_eq_singleHit (shape b.s u.T a) (seeds b.e u.z.1) (u.i+1) j s(x,y)
  | batch disabled =>
      exact scan_eq_combinedHit (shape b.s u.T a) (seeds b.e u.z.1) (u.i+1) disabled s(x,y)

end PathPrinting.Forest.Arbor
