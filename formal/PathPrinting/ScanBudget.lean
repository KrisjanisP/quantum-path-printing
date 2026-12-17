module

public import PathPrinting.Prepare

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

open SimpleGraph

variable {V : Type}

def meteredCount (next : Next V) (y : V) : ℕ → V → ℕ × ℕ
  | 0, _ => (0,0)
  | n+1, x =>
    match next x y with
    | none => (0,1)
    | some (_,v) =>
      let a := meteredCount next y n v
      (a.1+1,a.2+1)

theorem meteredCount_hits (next : Next V) (y : V) (n : ℕ) (x : V) :
    (meteredCount next y n x).1 = countFirst next y n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    cases h : next x y with
    | none => simp [meteredCount, countFirst, h]
    | some e =>
      rcases e with ⟨u,v⟩
      simp [meteredCount, countFirst, h, ih, Nat.add_comm]

theorem meteredCount_calls (next : Next V) (y : V) (n : ℕ) (x : V) :
    (meteredCount next y n x).2 ≤ n ∧
      (meteredCount next y n x).2 ≤ (meteredCount next y n x).1+1 := by
  induction n generalizing x with
  | zero => simp [meteredCount]
  | succ n ih =>
    cases h : next x y with
    | none => simp [meteredCount, h]
    | some e =>
      rcases e with ⟨u,v⟩
      have hb := ih v
      simp only [meteredCount, h]
      omega

namespace CutPlan

variable {G : SimpleGraph V} (Q : CutPlan G)

def meteredPrepare (x y : V) (i : ℕ) (A : Q.Stamps)
    (one : Fin Q.L → Next V) (many : Finset (Fin Q.L) → Next V) :
    (Q.Stamps × ℕ) × ℕ := by
  classical
  let D := Q.marked A i ∪ Finset.univ.filter fun j =>
    Q.N^16 < (meteredCount (one j) y (Q.N^16+1) x).1
  let total := ∑ j : Fin Q.L, (meteredCount (one j) y (Q.N^16+1) x).2
  let a := meteredCount (many D) y (Q.L*Q.N^16) x
  exact ((Q.mark A i D, 1+a.1), total+a.2)

theorem meteredPrepare_result (x y : V) (i : ℕ) (A : Q.Stamps)
    (one : Fin Q.L → Next V) (many : Finset (Fin Q.L) → Next V) :
    (Q.meteredPrepare x y i A one many).1 = Q.prepare x y i A one many := by
  simp [meteredPrepare, prepare, overloaded, meteredCount_hits]

theorem meteredPrepare_calls (x y : V) (i : ℕ) (A : Q.Stamps)
    (one : Fin Q.L → Next V) (many : Finset (Fin Q.L) → Next V) :
    (Q.meteredPrepare x y i A one many).2 ≤
      Q.L*(Q.N^16+1)+Q.L*Q.N^16 := by
  classical
  unfold meteredPrepare
  dsimp only
  have hs : (∑ j : Fin Q.L, (meteredCount (one j) y (Q.N^16+1) x).2) ≤
      Q.L*(Q.N^16+1) := by
    calc
      _ ≤ ∑ _j : Fin Q.L, (Q.N^16+1) :=
        Finset.sum_le_sum (fun j _ => (meteredCount_calls (one j) y _ x).1)
      _ = _ := by simp
  exact Nat.add_le_add hs (meteredCount_calls _ _ _ _).1

end CutPlan
end PathPrinting.Forest
