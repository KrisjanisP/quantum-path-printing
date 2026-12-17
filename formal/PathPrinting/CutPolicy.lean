module

public import PathPrinting.FilterScene

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.CutPlan
open SimpleGraph
variable {V : Type} {G F : SimpleGraph V} {Q : CutPlan G} {σ : Q.Seeds}
  {i : ℕ} {P : Sym2 V → Bool}

abbrev Levels (Q : CutPlan G) := Fin Q.L → Fin (Q.m+1)

def fires (Q : CutPlan G) (σ : Q.Seeds) (L : Q.Levels) (e : Sym2 V) :=
  ∃ k, Q.hit σ (L k) k e

namespace Scene

def stamps : Q.Scene σ i F P → Q.Stamps
  | .plain a | .boundary a _ | .single a _ | .combined a _ => a

/-- The extra cut for a predicate deletion has at most one threshold
per position, even when decoding against a different checkpoint. -/
def extra : Q.Scene σ i F P → Fin Q.L → Option ℕ
  | .plain _ => fun _ => none
  | .boundary a j => fun k => some (lastActive j (a k))
  | .single _ j => fun k => if k = j then some (i+1) else none
  | .combined _ D => fun k => if k ∈ D then none else some (i+1)

def levels (C : Q.Scene σ i F P) (drop : Bool) : Q.Levels :=
  fun k =>
    let b := lastActive i (C.stamps k)
    let j := if drop then max b ((C.extra k).getD 0) else b
    ⟨min j Q.m, Nat.lt_succ_of_le (min_le_right _ _)⟩

theorem base (C : Q.Scene σ i F P) : F = Q.filterAt σ C.stamps i := by
  cases C <;> rfl

theorem extra_iff (C : Q.Scene σ i F P)
    (hm : ∀ i j, i ≤ j → ∀ k e, Q.hit σ i k e → Q.hit σ j k e)
    {x y : V} (h : G.Adj x y) :
    P s(x,y) = true ↔ ∃ k j, C.extra k = some j ∧ Q.hit σ j k s(x,y) := by
  classical
  cases C with
  | plain => simp [extra]
  | boundary a j =>
    simp only [extra,Option.some.injEq,exists_eq_left']
    rw [← Q.reject_last σ hm a _ j]
    simp [outside,filterAt,h]
  | single a j =>
    simp [extra,singleHit,ite_eq_iff]
  | combined a D =>
    rw [combinedHit,decide_eq_true_eq]
    simp [extra,cuts,ite_eq_iff]

variable [Fintype V] {s t : V} {p : G.Walk s t} {T a : ℕ}
  {σ : (scheme p T a).Seeds}

/-- Merging two deletion filters takes the greater of their last
active levels at each position. The result uses one hit per position. -/
theorem levels_iff (C : (scheme p T a).Scene σ i F P)
    (hn : 4 ≤ Nat.clog 2 (Fintype.card V)) (drop : Bool) {x y : V} (h : G.Adj x y) :
    (scheme p T a).fires σ (C.levels drop) s(x,y) ↔
      (scheme p T a).reject σ C.stamps s(x,y) i = true ∨ (drop = true ∧ P s(x,y) = true) := by
  let Q := scheme p T a
  have hm : ∀ i j, i ≤ j → ∀ k e, Q.hit σ i k e → Q.hit σ j k e :=
    fun _ _ h => scheme_hit_mono p T a σ h
  rw [reject_last _ σ hm, C.extra_iff hm h]
  simp only [fires,levels,scheme_hit_min p T a hn]
  cases drop
  · simp
  · simp only [↓reduceIte,true_and]
    constructor
    · rintro ⟨k,hk⟩
      by_cases hj : (C.extra k).getD 0 ≤ lastActive i (C.stamps k)
      · rw [max_eq_left hj] at hk
        exact .inl ⟨k,hk⟩
      · rw [max_eq_right (le_of_not_ge hj)] at hk
        cases he : C.extra k with
        | none => simp [he] at hj
        | some j => exact .inr ⟨k,j,he,by simpa only [he,Option.getD_some] using hk⟩
    · rintro (⟨k,hk⟩ | ⟨k,j,he,hk⟩)
      · exact ⟨k,hm _ _ (le_max_left _ _) k _ hk⟩
      · refine ⟨k,hm _ _ ?_ k _ hk⟩
        rw [he]
        exact le_max_right _ _

theorem adj_iff (C : (scheme p T a).Scene σ i F P)
    (hn : 4 ≤ Nat.clog 2 (Fintype.card V)) (drop : Bool) {x y : V} (h : G.Adj x y) :
    ¬ (scheme p T a).fires σ (C.levels drop) s(x,y) ↔
      F.Adj x y ∧ (drop = true → P s(x,y) ≠ true) := by
  have he : F.Adj x y ↔ (scheme p T a).reject σ C.stamps s(x,y) i ≠ true := by
    conv => lhs; rw [C.base]
    simp only [filterAt,deleteEdges_adj,h,true_and,Set.mem_ofPred_eq]
  rw [C.levels_iff hn drop h,he]
  tauto

end Scene
end PathPrinting.Forest.CutPlan
