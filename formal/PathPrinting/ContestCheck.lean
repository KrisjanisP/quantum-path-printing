module

public import PathPrinting.ContestFeed

@[expose] public section
noncomputable section
namespace PathPrinting
open SimpleGraph Paid

theorem Paid.Bound.certain {A : Type} {p : Paid A} {m : ℕ} {δ : ℝ} {P : A → Prop}
    (h : Bound p m) (hδ : 0 ≤ δ) (hp : ∀ a ∈ p.support, P a.1) :
    Meets p P m δ := by
  have hz : p.toOuterMeasure {a | ¬ (P a.1 ∧ (a.2:ℝ) ≤ m)} = 0 := by
    rw [PMF.toOuterMeasure_apply_eq_zero_iff,Set.disjoint_left]
    exact fun a ha hn => hn ⟨hp a ha,Nat.cast_le.mpr (h a ha)⟩
  unfold Meets Confidence.miss
  rw [hz,ENNReal.toReal_zero]
  exact hδ

namespace Electrical

variable {V I S : Type} [DecidableEq V] {D F : SimpleGraph V} {x y : V}
  {read : Fetch V I} {e f k : D.edgeSet} {n fuel m fee : ℕ} {δ T : ℝ}
  {step : Scribe (Arrow V I) S} {s : S}

def Delivered (F : SimpleGraph V) (read : Fetch V I) (x y : V) (d : ℕ)
    (z : Bool × List (Arrow V I)) :=
  z.1 = true ∧ ∃ q : F.Walk x y, q.length = d ∧ Spells read q z.2

/-- A correct backup on a required deletion has the same length as
an optimum before deletion. No optimality assumption enters `dry`. -/
theorem dry_required (hr : Represents F read) (hd : F ≤ D)
    (hn : D.dist x y ≤ n) (ht : T + D.dist x y*(fee:ℝ) ≤ m)
    (h : Meets (step.run fuel s) (Delivered F read x y (D.dist x y)) T δ) :
    Meets (dry step fuel s m fee read x y e.val f.val n) (Checked D x y e f k) m δ := by
  have hl : ∀ z, Delivered F read x y (D.dist x y) z → z.2.length ≤ D.dist x y := by
    rintro z ⟨_,q,hq,hw⟩
    exact hw.length.le.trans hq.le
  have hh := (Scribe.surcharge_meets h hl).timeout ht
  rw [dry_eq]
  apply (hh.weaken (fun _ hz => hz) ht le_rfl).send
  rintro w ⟨⟨b,l⟩,rfl,hb,q,hq,hs⟩
  change b = true at hb
  subst b
  refine ⟨fun _ h' => (verify_sound hr hd h').2,fun _ => ?_⟩
  obtain ⟨r,hv,he⟩ := hs.complete e.val f.val (hq.le.trans hn)
  exact ⟨r,hv,he.trans hq⟩

/-- Even a completely untrustworthy call cannot forge a short walk.
This branch has no hypothesis on its controller, fuel or success rate. -/
theorem dry_other (hr : Represents F read) (hd : F ≤ D)
    (hk : OnOptimum D x y k) (hδ : 0 ≤ δ) :
    Meets (dry step fuel s m fee read x y e.val f.val n) (Checked D x y e f k) m δ := by
  apply (dry_bound _ _ _ _ _ _ _ _ _ _ _).certain hδ
  rintro ⟨z,j⟩ hj
  refine ⟨?_,fun hbad => (hbad hk).elim⟩
  intro r he
  change z = some r at he
  subst z
  exact (dry_sound hr hd hj).2.2

end Electrical
end PathPrinting
