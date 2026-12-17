module

public import PathPrinting.FrameRun
public import PathPrinting.SortPublic

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open Paid SimpleGraph Ten

variable {V I : Type} [DecidableEq V] [Fintype V] {R : Rules} {g n : ℕ} {β α : ℝ}
  (G : SimpleGraph V) (c : V → ℕ) (slots : List I)

private theorem choose_congr {S T : Type} (C : Scheme) (D : SimpleGraph V) (a : Fetch V I)
    (x y : V) {r : Runner V I S} {q : Runner V I T}
    (he : ∀ m, r.attempt D a x y C.A.b.n m = q.attempt D a x y C.A.b.n m) :
    C.choose G c slots D a x y r = C.choose G c slots D a x y q := by
  simp only [Scheme.choose,Kit.online,he]

namespace Spool

/-- Every backup starts its own printer with a strictly smaller
allowance. The same routine serves a failed, speculative or required
attempt. Neither the remaining budget nor the output is a selection input. -/
def machine (R : Rules) (g n d : ℕ) : Runner V I (State V I d) :=
  let C := driver R g n
  runner (fun j D a x y =>
    let r := machine R g n j.val
    (C.A.counted G D x y R c a r (256*size n^80) (C.issue G c x y)).send
      (locate slots a)) C.fee
termination_by d
decreasing_by exact j.isLt

theorem machine_eq (h : Public R g n β α) (d : ℕ) :
    machine G c slots R g n d = model (driver R g n) G c slots d := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    rw [machine]
    dsimp only [model]
    congr 1
    funext j D a x y
    rw [ih j.val j.isLt,Ten.Public.counted G D x y c a _ h]
    exact choose_congr G c slots (driver R g n) D a x y
      (r := model (driver R g n) G c slots j.val)
      (q := baseline (driver R g n) G c slots j.val)
      (attempt_eq _ G c slots j.val D a x y _)

theorem machine_attempt (h : Public R g n β α) (d : ℕ) (D : SimpleGraph V)
    (a : Fetch V I) (x y : V) (b m : ℕ) :
    (machine G c slots R g n d).attempt D a x y b m =
      (baseline (driver R g n) G c slots d).attempt D a x y b m := by
  rw [machine_eq G c slots h,attempt_eq]

theorem machine_source (h : Public R g n β α) (d : ℕ) (D : SimpleGraph V)
    (a : Fetch V I) (x y : V) (k m : ℕ) :
    (source D a x y (machine G c slots R g n d)).limited k none m =
      (source D a x y (baseline (driver R g n) G c slots d)).limited k none m := by
  rw [machine_eq G c slots h,source_eq]

end Spool
end PathPrinting.Electrical
