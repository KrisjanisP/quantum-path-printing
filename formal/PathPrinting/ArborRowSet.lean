module

public import PathPrinting.ArborRowSchedule
public import PathPrinting.ArborRowTile

@[expose] public section
namespace PathPrinting.Bits.Schedule
open Tile

variable {S : Type} {w : ℕ} {A B : Bank S w} {g : List (Tile w)}

def row (g : List (Tile w)) : Schedule w :=
  single (fun p => (g[p.1.val]?.getD (lit 0)) p.2)

abbrev Places (A : Bank S w) := List.Forall₂ (fun g x => Writes g A x)

private theorem value (h : Places A g B) (j : ℕ) (s : S) (i : Fin w) :
    ((g[j]?.getD (lit 0)) i).eval (encode 6 A s) =
      if hj : j < B.length then (B[j] s).getLsbD i.val else false := by
  induction h generalizing j with
  | nil => simp [lit,Cell.eval,Tap.eval]
  | cons hx _ ih =>
    cases j with
    | zero => simpa using hx s i
    | succ j => simpa using ih j

theorem row_runs (h : Places A g B) : (row g).Runs A B := by
  apply single_runs
  intro s
  funext p
  exact value h p.1 s p.2

def keep (j : ℕ) : ℕ → List (Tile w)
  | 0 => []
  | k+1 => copy j :: keep (j+1) k

/-- Copy a suffix by source positions. Only its length enters the generator. -/
theorem keep_places (A R : Bank S w) (h : A.length + R.length ≤ 6) :
    Places (A ++ R) (keep A.length R.length) R := by
  induction R generalizing A with
  | nil => exact .nil
  | cons x R ih =>
    have hs : From (A ++ x :: R) A.length x := by
      refine ⟨by simp only [List.length_cons] at h; omega,?_⟩
      rw [List.getElem?_append_right le_rfl,Nat.sub_self]
      rfl
    refine List.Forall₂.cons (copy_writes hs) ?_
    simpa using ih (A ++ [x]) (by simp at h ⊢; omega)

theorem flag_src {u : S → Bool} {j : ℕ} (hw : 0 < w) (h : From A j (Bits.flag w u)) (s : S) :
    (src j 0).eval (encode 6 A s) = u s := by
  rw [src_eval h]
  simp [Bits.flag,hw]

end PathPrinting.Bits.Schedule
