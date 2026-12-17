module

public import PathPrinting.TableValue
public import PathPrinting.TableRank

@[expose] public section
noncomputable section
namespace PathPrinting

theorem Paid.timeout_seq_congr {X Y : Type} (p : Paid X) {f g : X → Paid Y} (m : ℕ)
    (h : ∀ x i, (x,i) ∈ p.support → i ≤ m → (f x).timeout (m-i) = (g x).timeout (m-i)) :
    (p.seq f).timeout m = (p.seq g).timeout m := by
  rw [timeout_seq,timeout_seq]
  ext z
  simp only [PMF.bind_apply]
  apply tsum_congr
  rintro ⟨o,i⟩
  cases o with
  | none => rfl
  | some x =>
    by_cases hz : p.timeout m (some x,i) = 0
    · simp [hz]
    have hs : (some x,i) ∈ (p.timeout m).support := hz
    obtain ⟨⟨y,j⟩,hy,he⟩ := (PMF.mem_support_map_iff _ _ _).mp hs
    split at he
    · rename_i hj
      cases he
      dsimp only
      rw [h _ _ hy hj]
    · cases he

namespace Balls.Table
open Paid

variable {V : Type} [LinearOrder V] {ask : Node V}

/-- This loop stops at the first return to an empty continuation.
Exhaustion returns an empty grid; the timed proof excludes that case. -/
def solve (ask : Node V) : ℕ → State V → Paid (Grid V)
  | 0, _ => ret []
  | k+1, s => match output s with
    | some g => ret g
    | none => (step ask s).seq (solve ask k)

theorem Productive.solve_eq (hp : Productive ask) {k : ℕ} (s : State V) (m : ℕ)
    (hk : rank s + 4*m < k) : (solve ask k s).timeout m = (value ask s).timeout m := by
  induction k generalizing s m with
  | zero => omega
  | succ k ih =>
    rw [solve]
    cases ho : output s with
    | some g => rw [value_done ask ho]
    | none =>
      rw [← value_step ask s]
      apply timeout_seq_congr
      intro u i hu hi
      have hr := hp.rank_step ho hu
      exact ih u (m-i) (by omega)

theorem Productive.build_eq (hp : Productive ask) (n : ℕ) (X Y : Finset V) (m : ℕ) :
    (solve ask (4*m+2) (.enter n X Y [])).timeout m = (build ask n X Y).timeout m := by
  rw [hp.solve_eq,value_start]
  simp only [rank,rankFrames]
  omega

end Balls.Table
end PathPrinting
