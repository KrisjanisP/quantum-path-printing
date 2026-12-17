module

public import PathPrinting.RetryTape
public import PathPrinting.ChanceProd

@[expose] public section
noncomputable section

namespace PathPrinting.Blocks.Thin

open SeedWalk
open scoped BigOperators

variable {Ω I : Type} [Fintype Ω] [Nonempty Ω] {δ : ℝ}

theorem chance_mono {U V : Set Ω} (h : U ⊆ V) : chance U ≤ chance V := by
  rw [chance_eq, chance_eq]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Finset.card_le_card
    (Set.Finite.toFinset_mono (hs := U.toFinite) (ht := V.toFinite) h)

theorem chance_both {P Q : Ω → Prop} {α β : ℝ}
    (h : chance {w | ¬ P w} ≤ α) (g : chance {w | ¬ Q w} ≤ β) :
    chance {w | ¬ (P w ∧ Q w)} ≤ α + β := by
  classical
  apply le_trans _ (add_le_add h g)
  rw [chance_avg, chance_avg, chance_avg]
  unfold avg
  rw [← add_div, ← Finset.sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro w _
  by_cases hp : P w <;> by_cases hq : Q w <;> simp [hp, hq]

theorem chance_forall (s : Finset I) (P : I → Ω → Prop)
    (h : ∀ i ∈ s, chance {w | ¬ P i w} ≤ δ) :
    chance {w | ¬ ∀ i ∈ s, P i w} ≤ s.card * δ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [chance_avg]
      simp [avg_const]
  | @insert i t hi ih =>
      have he : {w | ¬ ∀ j ∈ insert i t, P j w} =
          {w | ¬ (P i w ∧ ∀ j ∈ t, P j w)} := by
        ext w
        simp only [Set.mem_ofPred_eq, Finset.forall_mem_insert]
      rw [he, Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
        add_comm]
      exact chance_both (h i (Finset.mem_insert_self _ _))
        (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem adaptive {l : ℕ} (P : ℕ → (Fin l → Ω) → Prop)
    (h : ∀ j : Fin l, ∀ w : Fin l → Ω,
      chance {a : Ω | ¬ P j.val (Function.update w j a)} ≤ δ) :
    chance {w : Fin l → Ω | ¬ ∀ j < l, P j w} ≤ l * δ := by
  classical
  have hjlim (j : Fin l) : chance {w : Fin l → Ω | ¬ P j.val w} ≤ δ := by
    let e : ((Fin l → Ω) × Ω) ≃ ((Fin l → Ω) × Ω) :=
      Function.Involutive.toPerm (fun x => (Function.update x.1 j x.2, x.1 j)) (by
        rintro ⟨w, a⟩
        simp [Function.update_idem, Function.update_eq_self])
    let X : Set ((Fin l → Ω) × Ω) := {x | ¬ P j.val (Function.update x.1 j x.2)}
    let Y : Set ((Fin l → Ω) × Ω) := {x | ¬ P j.val x.1}
    have hswap : chance X = chance Y := by
      rw [chance_avg, chance_avg]
      exact avg_equiv e (fun x => @ite ℝ (x ∈ Y) (Classical.propDecidable _) 1 0)
    have hmarginal : chance Y = chance {w : Fin l → Ω | ¬ P j.val w} := by
      rw [chance_fibers, chance_avg {w : Fin l → Ω | ¬ P j.val w}]
      congr 1
      funext w
      by_cases hw : P j.val w <;> simp [Y, hw, chance_avg, avg_const]
    rw [← hmarginal, ← hswap, chance_fibers, ← avg_const (A := Fin l → Ω) δ]
    unfold avg
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Finset.sum_le_sum
    intro w _
    exact h j w
  simpa only [Finset.mem_range, Finset.card_range] using
    chance_forall (Finset.range l) P (fun j hj => hjlim ⟨j, Finset.mem_range.mp hj⟩)

end PathPrinting.Blocks.Thin
