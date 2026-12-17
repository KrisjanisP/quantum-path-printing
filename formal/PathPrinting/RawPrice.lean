module

public import PathPrinting.BitThread

@[expose] public section
noncomputable section
namespace PathPrinting

theorem Confidence.miss_support {A : Type} {p : PMF A} {ok good : A → Prop}
    (h : ∀ a ∈ p.support, ok a → good a) : miss p good ≤ miss p ok := by
  have he : miss p good = miss p (fun a => a ∈ p.support → good a) := by
    unfold miss
    congr 1
    apply PMF.toOuterMeasure_apply_eq_of_inter_support_eq
    ext a
    simp only [Set.mem_inter_iff,Set.mem_ofPred_eq]
    tauto
  rw [he]
  exact miss_mono (fun a hok ha => h a ha hok)

namespace Flat
variable {V S M : Type} {P : Pricing} {r : Flat P V S} {k u v m a : ℕ} {x : S}
  {f : S → ℕ} {t δ : ℝ} {ok : Option Bool × List V → Prop}

theorem Threads.debit_eq {R : Flat P V (S × M)} {F : S × M → ℕ}
    (h : Threads r f R F) (y : S × M) : debit (R y) = debit (r y.1) := by
  obtain ⟨_,m',he⟩ := h y.1 y.2
  rw [Prod.mk.eta] at he
  rw [he]
  cases r y.1 <;> rfl

/-- Replace the power invoice by the accumulated local charges.
The step count and the entire append-only output are retained. -/
def reprice (r : Flat P V S) (f : S → ℕ) (k : ℕ) (x : S) :
    Paid ((Option Bool × List V) × ℕ) :=
  (assess r f k x).map Prod.fst

theorem reprice_output (r : Flat P V S) (f : S → ℕ) (k : ℕ) (x : S) :
    (reprice r f k x).map Prod.fst = (observe r k x).map Prod.fst := by
  rw [← assess_send r f k x]
  simp only [reprice,Paid.send,PMF.map_comp]
  rfl

theorem reprice_cap (h : ∀ x, f x ≤ u*debit (r x)+v)
    (hc : ∀ z ∈ (observe r k x).support, z.2 ≤ m ∧ z.1.2 ≤ 5*z.2+a) :
    (reprice r f k x).Bound ((u+5*v)*m+v*a) := by
  intro y hy
  obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
  have ho : (z.1.1,z.2) ∈ (observe r k x).support := by
    rw [← assess_send r f k x]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨z,hz,rfl⟩
  obtain ⟨hb,hs⟩ := hc _ ho
  have hc' : z.1.1.2 ≤ 5*m+a := hs.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hb) _)
  calc
    z.1.2 ≤ u*z.2 + v*z.1.1.2 := assess_affine h _ _ z hz
    _ ≤ u*m + v*(5*m+a) := Nat.add_le_add (Nat.mul_le_mul_left _ hb) (Nat.mul_le_mul_left _ hc')
    _ = _ := by ring

theorem reprice_meets (h : ∀ x, f x ≤ u*debit (r x)+v)
    (hg : (observe r k x).Meets (OnTime ok t a) t δ) :
    (reprice r f k x).Meets (OnTime ok t a) (((u:ℝ)+5*v)*t+v*a) δ := by
  rw [← assess_send r f k x,Paid.meets_send_iff] at hg
  unfold Paid.Meets reprice Confidence.miss
  rw [PMF.toOuterMeasure_map_apply]
  change Confidence.miss (assess r f k x)
    (fun z => OnTime ok t a z.1.1 ∧ (z.1.2:ℝ) ≤ ((u:ℝ)+5*v)*t+v*a) ≤ δ
  refine le_trans (Confidence.miss_support ?_) hg
  intro z hz hgood
  obtain ⟨⟨hok,hs⟩,hw⟩ := hgood
  refine ⟨⟨hok,hs⟩,?_⟩
  have ha : (z.1.2:ℝ) ≤ u*(z.2:ℝ)+v*(z.1.1.2:ℝ) := by
    exact_mod_cast assess_affine h k x z hz
  calc
    _ ≤ u*(z.2:ℝ)+v*(z.1.1.2:ℝ) := ha
    _ ≤ u*t+v*(5*t+a) := add_le_add (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _))
    _ = _ := by ring

end Flat
end PathPrinting
