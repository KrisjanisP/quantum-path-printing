module

public import PathPrinting.Paid

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Kruskal
open Paid

/-- Paid counterpart of `Forest.descend`. The upper endpoint is
exclusive; a maximum m first connects its pair at m+1. -/
def locate (ask : ℕ → Paid Bool) : ℕ → ℕ → Paid ℕ
  | 0, lo => ret lo
  | d+1, lo => (ask (lo+2^d)).seq fun b =>
      locate ask d (if b then lo else lo+2^d)

theorem locate_meets {T δ : ℝ} (hδ : 0 ≤ δ) {ask : ℕ → Paid Bool} {m : ℕ}
    (h : ∀ k, Meets (ask k) (fun b => b = true ↔ m < k) T δ)
    {d lo : ℕ} (hl : lo ≤ m) (hr : m < lo+2^d) :
    Meets (locate ask d lo) (· = m) (d*T) (d*δ) := by
  induction d generalizing lo with
  | zero =>
    simp only [pow_zero] at hr
    exact ret_meets (by omega) (by simp) (by simp)
  | succ d ih =>
    rw [locate,Nat.cast_succ,add_mul,add_mul,one_mul,one_mul,add_comm _ T,add_comm _ δ]
    apply (h _).seq (by positivity)
    intro b hb
    rw [pow_succ] at hr
    split
    · rename_i ht
      exact ih hl (hb.mp ht)
    · rename_i ht
      exact ih (le_of_not_gt (mt hb.mpr ht)) (by omega)

theorem locate_bound {ask : ℕ → Paid Bool} {C : ℕ} (h : ∀ k, Bound (ask k) C)
    (d lo : ℕ) : Bound (locate ask d lo) (d*C) := by
  induction d generalizing lo with
  | zero => exact ret_bound _ _
  | succ d ih =>
    rw [locate,Nat.succ_mul,add_comm (d*C) C]
    exact (h _).seq fun _ => ih _

end PathPrinting.Blocks.Kruskal
