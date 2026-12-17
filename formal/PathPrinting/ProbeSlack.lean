module

public import PathPrinting.ProbeStage

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Terminal

open Dialogue Schedule Finset
variable {I : Type} (J n : ℕ)

/-- Failed calibration at the last clock pays for the unused follow-up.
The decision uses only the row just observed. -/
def probeSlack (I : Type) : ∀ z, (menu I J n).Answer z → ℕ :=
  fun (z : I × Index J) (v : ℝ) =>
    if z.2.2 = false ∧ z.2.1 = Fin.last J ∧ ¬ v ≤ 1/128
    then n * steps (tick J) 10 else 0

theorem cal_slack (e : Index J → ℝ) :
    let o := first e (1/128)
    (∑ j ∈ Iic (o.getD (Fin.last J)),
      if j = Fin.last J ∧ ¬ e (j,false) ≤ 1/128 then n * steps (tick J) 10 else 0) =
      if o = none then extra n o else 0 := by
  intro o
  cases ho : o with
  | none =>
    have hn : ¬ e (Fin.last J,false) ≤ 1/128 := by
      intro h
      obtain ⟨j,_,hj,_⟩ := first_some _ _ _ h
      cases ho.symm.trans hj
    rw [Option.getD_none,sum_eq_single_of_mem (Fin.last J) (mem_Iic.mpr le_rfl)]
    · rw [ite_eq_left (And.intro rfl hn),ite_eq_left rfl]
      rfl
    · intro j _ hj
      simp [hj]
  | some i =>
    have hi : e (i,false) ≤ 1/128 := by
      unfold o first at ho
      split at ho
      · rename_i h
        obtain rfl := Option.some.inj ho
        exact (mem_filter.mp (min'_mem _ h)).2
      · contradiction
    simp only [Option.getD_some,reduceCtorEq,↓reduceIte]
    apply sum_eq_zero
    intro j hj
    rw [ite_eq_right]
    rintro ⟨rfl,h⟩
    have he := le_antisymm (mem_Iic.mp hj) (Fin.le_last i)
    exact h (he.symm ▸ hi)

theorem cal_spec (i : I) (e : Matrix I J) :
    let o := first (e i) (1/128)
    (calibrateAt J n i).eval e = o ∧
      (calibrateAt J n i).fee (probeSlack J n I) e =
        upTo n o + if o = none then extra n o else 0 := by
  let f := fun j : Fin (J+1) => fun w : Matrix I J => w i (j,false)
  have he := through_spec f (1/128) (calBit J n i) (probeSlack J n I) e
    (fun j => by simp [calBit,Dialogue.get,eval,menu,f])
  have ho : first (K := J) (fun z => f z.1 e) (1/128) = first (e i) (1/128) := rfl
  simp only [ho] at he
  refine ⟨congrArg Prod.fst he, (congrArg Prod.snd he).trans ?_⟩
  have hs := cal_slack J n (e i)
  rw [← hs,upTo,← sum_add_distrib]
  dsimp only
  refine sum_congr rfl ?_
  intro j _
  simp [calBit,Dialogue.get,fee,probeSlack,menu]

theorem readAt_spec (i : I) (accept : ℝ → Bool) (e : Matrix I J) :
    (readAt J n i accept).eval e = accept (reading (e i)) ∧
      (readAt J n i accept).fee (probeSlack J n I) e = powers n (e i) := by
  obtain ⟨he,hf⟩ := cal_spec J n i e
  rw [readAt,eval_bind,fee_bind,he,hf,powers_split,reading]
  cases first (e i) (1/128) <;> simp [Dialogue.get,eval,fee,menu,extra,probeSlack]

end PathPrinting.Forest.Terminal
