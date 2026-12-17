module

public import PathPrinting.SlotWiring

@[expose] public section
noncomputable section
namespace PathPrinting.Physical
open Slots

private theorem match_fibers {I J R : Type} [Fintype I] [Fintype J] [DecidableEq R]
    (f : I → R) (g : J → R)
    (h : ∀ r, (∑ i, if f i = r then (1:ℝ) else 0) = ∑ j, if g j = r then (1:ℝ) else 0) :
    ∃ e : I ≃ J, ∀ i, g (e i) = f i := by
  have hr (r : R) : Fintype.card {i // f i = r} = Fintype.card {j // g j = r} := by
    rw [Fintype.card_subtype,Fintype.card_subtype]
    have he := h r
    rw [Finset.sum_boole,Finset.sum_boole] at he
    exact_mod_cast he
  let e (r : R) := Fintype.equivOfCardEq (hr r)
  refine ⟨(Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv g)),?_⟩
  intro i
  exact (e (f i) ⟨i,rfl⟩).property

/-- Non-vacuity of the local basis assumption. This does not construct
an efficient numbering of the retained slots from raw graph queries. -/
theorem wiring_exists {V A E D : Type} [Fintype V] [Fintype A] [Fintype E] [Fintype D]
    (L : Slots.Layout V A E D) (p q : ℕ)
    (hv : L.Valid (fun _ => (2:ℝ)^p) ((2:ℝ)^q)) : Nonempty (Wiring L p q) := by
  classical
  let f := fun i => (L.owner i,L.isAux i)
  let g := fun j : V × Loc p q => (j.1,auxiliary j.2)
  have hh (r : V × Bool) :
      (∑ i, if f i = r then (1:ℝ) else 0) = ∑ j, if g j = r then (1:ℝ) else 0 := by
    rcases r with ⟨v,t⟩
    rw [Fintype.sum_prod_type]
    have hr : (∑ w, ∑ j, if g (w,j) = (v,t) then (1:ℝ) else 0) =
        ∑ j, if auxiliary (p := p) (q := q) j = t then (1:ℝ) else 0 := by
      rw [Finset.sum_eq_single v]
      · simp [g]
      · intro w _ hw
        simp [g,hw]
      · simp
    rw [hr]
    conv_rhs => rw [Fintype.sum_sum_type]
    simp only [f,Prod.mk.injEq]
    cases t
    · rw [hv.1 v]
      simp [auxiliary]
    · rw [hv.2 v]
      simp [auxiliary,pow_add,mul_comm]
  obtain ⟨e,he⟩ := match_fibers f g hh
  exact ⟨⟨e,fun i => congrArg Prod.fst (he i),fun i => congrArg Prod.snd (he i)⟩⟩

end PathPrinting.Physical
