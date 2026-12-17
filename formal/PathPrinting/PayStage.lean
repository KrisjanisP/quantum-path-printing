module

public import PathPrinting.PayContest
public import PathPrinting.PayLight

@[expose] public section
noncomputable section
namespace PathPrinting
open Paid SimpleGraph

theorem Subsidy.prepend {A B : Type} {p : Paid A} {f : A → Paid B} {k a : ℕ} {Q : Pricing}
    (h : Subsidy Q k 0 p) (hf : ∀ x, Subsidy Q k a (f x)) :
    Subsidy Q k a (p.seq f) := by simpa only [zero_add] using h.seq hf

namespace Electrical
variable {V A : Type} {G D : SimpleGraph V} {k a : ℕ} {Q : Pricing}

theorem fresh_code {cmp : A → A → Paid A} {p : Paid (Option A)}
    (h : Subsidy Q k a p) (hc : ∀ x y, Subsidy Q k 0 (cmp x y)) (n : ℕ) (s : Option A) :
    Subsidy Q k (n*a) (playFresh cmp p n s) := by
  have hn (u v : Option A) : Subsidy Q k 0 (playNext cmp u v) := by
    cases u with
    | none => exact Subsidy.ret _ _ _ _
    | some x =>
      cases v with
      | none => exact Subsidy.ret _ _ _ _
      | some y => exact (hc x y).send _
  induction n generalizing s with
  | zero => exact Subsidy.ret _ _ _ _
  | succ n ih =>
    rw [playFresh,Nat.succ_mul,Nat.add_comm (n*a)]
    exact h.seq fun v => (hn s v).prepend ih

namespace Dial
variable [Fintype V] (C : Dial V) (hd : D ≤ G) (hp : 0 < C.P.shots) (hk : 0 < k)
include hd hp hk

theorem orderedCut_code (x y : V) (R : Rules) (b : Batch) :
    Subsidy (Shot G C.c) k (b.count*C.stride) (C.orderedCut D x y R b) := by
  unfold orderedCut
  apply (C.row_code hd hp k x y b.K b.count b.drawPrice).seq (b := 0)
  exact fun d => (Subsidy.paid (C.scoreCounts_code hd x y b.K d) hk).send _

theorem cut_code (x y : V) (R : Rules) (b : Batch) :
    Subsidy (Shot G C.c) k (b.count*C.stride) (C.cut D x y R b) := by
  rw [← C.orderedCut_eq hp]
  exact (C.orderedCut_code hd hp hk x y R b).send _

/-- Two row allowances. Duel prices are paid by the recursively
executed attempts, each at its own local deadline. -/
theorem choice_code (x y : V) (R : Rules) (b : Batch) (call : Backup D)
    (hc : ∀ e f j, Subsidy (Shot G C.c) k 0 (call e f j)) :
    Subsidy (Shot G C.c) k ((b.count+b.count)*C.stride) (C.chooseFresh D x y R b call) := by
  have hh (u v : Contender D) : Subsidy (Shot G C.c) k 0 (duel call u v) :=
    (hc _ _ _).prepend fun t => (hc _ _ _).send (winner u v t)
  rw [Nat.add_mul,chooseFresh]
  apply (C.cut_code hd hp hk x y R b).seq
  rintro (_|w)
  · exact Subsidy.ret _ _ _ _
  · exact (fresh_code (C.entry_code hd hp hk x y R b w) hh b.count none).send _

end Dial
end Electrical
end PathPrinting
