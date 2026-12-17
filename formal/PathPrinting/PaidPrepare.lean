module

public import PathPrinting.OverloadLaw
public import PathPrinting.MeasuredCount
public import PathPrinting.Fees

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.CutPlan

open SimpleGraph
open scoped BigOperators

variable {V : Type} {G : SimpleGraph V} (Q : CutPlan G)

def prepCall (x y : V) (i : ℕ) (A : Q.Stamps)
    (single : Fin Q.L → V → V → Paid (Option (V × V)))
    (joint : Finset (Fin Q.L) → V → V → Paid (Option (V × V))) :
    Paid (Q.Stamps × ℕ) :=
  Paid.seq (overloadedCall (fun j => countCall (single j) y (Q.N^16+1) x)
    (Q.N^16) (List.finRange Q.L)) fun result =>
      let D := Q.marked A i ∪ result.1
      Paid.send (countCall (joint D) y (Q.L*Q.N^16) x)
        (fun z => (Q.mark A i D, 1+z.1))

theorem prepCall_good (x y : V) (i : ℕ) (A : Q.Stamps)
    (single : Fin Q.L → V → V → Paid (Option (V × V)))
    (joint : Finset (Fin Q.L) → V → V → Paid (Option (V × V)))
    (one : Fin Q.L → Next V) (many : Finset (Fin Q.L) → Next V)
    {t δ : ℝ} (hd : 0 ≤ δ)
    (hs : ∀ j n, Paid.Meets (countCall (single j) y n x)
      (· = meteredCount (one j) y n x) ((meteredCount (one j) y n x).2 * t) (n * δ))
    (hm : ∀ D n, Paid.Meets (countCall (joint D) y n x)
      (· = meteredCount (many D) y n x) ((meteredCount (many D) y n x).2 * t) (n * δ)) :
    Paid.Meets (Q.prepCall x y i A single joint) (· = Q.prepare x y i A one many)
      ((Q.meteredPrepare x y i A one many).2 * t) (Q.scanLimit * δ) := by
  classical
  let S := Finset.univ.filter fun j : Fin Q.L =>
    Q.N^16 < (meteredCount (one j) y (Q.N^16+1) x).1
  let D := Q.marked A i ∪ S
  have ho : Paid.Meets
      (overloadedCall (fun j => countCall (single j) y (Q.N^16+1) x)
        (Q.N^16) (List.finRange Q.L))
      (· = (S, ∑ j : Fin Q.L, (meteredCount (one j) y (Q.N^16+1) x).2))
      (((∑ j : Fin Q.L, (meteredCount (one j) y (Q.N^16+1) x).2 : ℕ) : ℝ) * t)
      (Q.L * ((Q.N^16+1 : ℕ) * δ)) := by
    convert (overloadedCall_good (mul_nonneg (Nat.cast_nonneg (Q.N^16+1)) hd)
      (fun j => hs j (Q.N^16+1))
      (Q.N^16) (List.finRange Q.L) (List.nodup_finRange Q.L)) using 1 <;>
      simp [S, Nat.cast_add, Nat.cast_pow]
  have hh : Paid.Meets (Q.prepCall x y i A single joint)
      (· = (Q.mark A i D, 1+(meteredCount (many D) y (Q.L*Q.N^16) x).1))
      (((∑ j : Fin Q.L, (meteredCount (one j) y (Q.N^16+1) x).2 : ℕ) : ℝ) * t +
        (meteredCount (many D) y (Q.L*Q.N^16) x).2 * t)
      (Q.L * ((Q.N^16+1 : ℕ) * δ) + (Q.L*Q.N^16 : ℕ) * δ) := by
    unfold prepCall
    apply ho.seq (mul_nonneg (Nat.cast_nonneg _) hd)
    intro a ha
    subst a
    exact (hm D (Q.L*Q.N^16)).send (fun z hz => by simp [hz, D])
  rw [← Q.meteredPrepare_result x y i A one many]
  simpa [prepCall, meteredPrepare, scanLimit, S, D, Nat.cast_add, Nat.cast_mul,
    add_mul, mul_assoc] using hh

theorem prepCall_cap (x y : V) (i : ℕ) (A : Q.Stamps)
    (single : Fin Q.L → V → V → Paid (Option (V × V)))
    (joint : Finset (Fin Q.L) → V → V → Paid (Option (V × V)))
    {M : ℕ} (hs : ∀ j a b, Paid.Bound (single j a b) M)
    (hm : ∀ D a b, Paid.Bound (joint D a b) M) :
    Paid.Bound (Q.prepCall x y i A single joint) (Q.scanLimit * M) := by
  have ho := overloadedCall_cap (fun j => countCall_cap (hs j) y (Q.N^16+1) x)
    (Q.N^16) (List.finRange Q.L)
  have hh := ho.seq (fun a =>
    (countCall_cap (hm (Q.marked A i ∪ a.1)) y (Q.L*Q.N^16) x).send
      (fun z => (Q.mark A i (Q.marked A i ∪ a.1), 1+z.1)))
  simpa [prepCall, scanLimit, Nat.add_mul, Nat.mul_assoc] using hh

end PathPrinting.Forest.CutPlan
