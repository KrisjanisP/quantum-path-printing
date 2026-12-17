module

public import PathPrinting.KruskalCross
public import PathPrinting.CrossChoice
public import PathPrinting.PayRow

@[expose] public section
namespace PathPrinting.Blocks.Kruskal
open SimpleGraph Electrical Balls Paid

variable {V : Type}

section Probes
variable [Fintype V] {D G : SimpleGraph V} {H : ℕ}

theorem query_bound [DecidableEq V] (C : Dial V) (H : ℕ) (D : SimpleGraph V)
    (key : Sym2 V → ℕ) (a b : V) (k : ℕ) :
    Bound (query C.P C.c H C.i D key a b k) C.stride := by
  unfold query
  split
  · exact ret_bound _ _
  · exact (C.shared_bound (below D key k) H a b).send _

theorem classify_bound (C : Dial V) (H : ℕ) (D : SimpleGraph V) (x y v : V) :
    Bound (classify C.P C.c H C.i D x y v) (2*C.stride) := by
  rw [two_mul]
  unfold classify
  split
  · exact ret_bound _ _
  split
  · exact ret_bound _ _
  have hr (u : V) : Bound (ratio C.P C.c H C.i D u v) C.stride := by
    unfold ratio
    split
    · exact ret_bound _ _
    · exact C.shared_bound D H u v
  exact (hr x).seq fun _ => (hr y).send _

theorem query_builds [DecidableEq V] (C : Dial V) (hd : D ≤ G) (hH : BinaryHeight H)
    (key : Sym2 V → ℕ) (a b : V) (k : ℕ) :
    Builds (Shot G C.c) (query C.P C.c H C.i D key a b k) := by
  unfold query
  split
  · exact Builds.ret _ _
  · exact (C.shared_code ((below_le D key k).trans hd) hH a b).send _

theorem classify_builds (C : Dial V) (hd : D ≤ G) (hH : BinaryHeight H) (x y v : V) :
    Builds (Shot G C.c) (classify C.P C.c H C.i D x y v) := by
  unfold classify
  split
  · exact Builds.ret _ _
  split
  · exact Builds.ret _ _
  exact (C.ratio_code hd hH x v).1.seq fun _ => (C.ratio_code hd hH y v).1.send _

end Probes

theorem pivot_builds {Q : Pricing} {read : V → V → ℕ → Paid Bool}
    (h : ∀ a b k, Builds Q (read a b k)) (d : ℕ) (decode : ℕ → V × V) (a b : V) :
    Builds Q (pivot d decode read a b) := by
  have hl (n lo : ℕ) : Builds Q (locate (read a b) n lo) := by
    induction n generalizing lo with
    | zero => exact Builds.ret _ _
    | succ n ih =>
      rw [locate]
      exact (h a b _).seq fun _ => ih _
  rw [pivot]
  exact (hl d 0).seq fun m => (h a (decode m).1 m).send _

theorem findStep_builds [DecidableEq V] {Q : Pricing} {step : V → V → Paid (V × V)}
    {label : V → Paid Bool} (hs : ∀ a b, Builds Q (step a b))
    (hl : ∀ z, Builds Q (label z)) (n : ℕ) (a b : V) :
    Builds Q (findStep step label n a b) := by
  have hk (x : V) (i : Bool) (z : V) : Builds Q (keep label x i z) := by
    unfold keep
    split
    · exact Builds.ret _ _
    · exact hl _
  induction n generalizing a b with
  | zero => exact Builds.ret _ _
  | succ n ih =>
    rw [findStep]
    apply (hs a b).seq
    intro e
    apply (hk _ _ _).seq
    intro i
    apply (hk _ _ _).seq
    intro j
    split_ifs
    · exact ih _ _
    · exact Builds.ret _ _
    · exact ih _ _

end PathPrinting.Blocks.Kruskal
