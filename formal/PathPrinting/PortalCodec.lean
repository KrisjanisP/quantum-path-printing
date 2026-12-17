module

public import PathPrinting.PortalLabel

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Portal
open SimpleGraph Finset

/-- Store a bounded tag at each portal; every other tag is determined. -/
theorem table_card {V X : Type} [Fintype V] [DecidableEq V] [Fintype X]
    (a : V) (H : ℕ) (Z : Finset V) :
    Nat.card {t : Table V X // (∀ v ∉ Z, t v = blank a H) ∧ (∀ v, (t v).score ≤ H+1)} ≤
      ((H+2)*Fintype.card V*(Fintype.card X+1))^Z.card := by
  let T := {t : Table V X // (∀ v ∉ Z, t v = blank a H) ∧ (∀ v, (t v).score ≤ H+1)}
  let Code := Z → Fin (H+2) × V × Option X
  let encode : T → Code := fun t v =>
    (⟨(t.val v).score, Nat.lt_succ_of_le (t.property.2 v)⟩, (t.val v).prev, (t.val v).seed)
  let restore (c : Code) : Table V X := fun v =>
    if hv : v ∈ Z then
      let tag := c ⟨v,hv⟩
      ⟨tag.1.val,tag.2.1,tag.2.2⟩
    else blank a H
  let decode : Code → T := fun c =>
    ⟨restore c, fun v hv => dite_eq_right hv, by
      intro v
      by_cases hv : v ∈ Z
      · simpa only [restore, dite_eq_left hv] using Nat.le_of_lt_succ (c ⟨v,hv⟩).1.isLt
      · simp [restore,hv,blank]⟩
  have hleft : Function.LeftInverse decode encode := by
    intro t
    apply Subtype.ext
    funext v
    by_cases hv : v ∈ Z
    · simp only [decode, restore, dite_eq_left hv, encode]
    · simpa only [decode, restore, dite_eq_right hv] using (t.property.1 v hv).symm
  change Nat.card T ≤ _
  have hc := Nat.card_le_card_of_injective encode hleft.injective
  simpa only [Nat.card_eq_fintype_card (α := Code), Code, Fintype.card_fun,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_option, Fintype.card_coe,
    Nat.mul_assoc] using hc

/-- Every agenda is an element of the portal set's powerset. -/
theorem agenda_card {V : Type} [DecidableEq V] (Z : Finset V) :
    Nat.card {s : Finset V // s ⊆ Z} ≤ 2^Z.card := by
  let encode : {s : Finset V // s ⊆ Z} → ↥Z.powerset :=
    fun s => ⟨s.val, Finset.mem_powerset.mpr s.property⟩
  have hinj : Function.Injective encode :=
    fun _ _ h => Subtype.ext (congrArg (fun s : ↥Z.powerset => s.val) h)
  have hc := Nat.card_le_card_of_injective encode hinj
  simpa only [Nat.card_eq_fintype_card (α := ↥Z.powerset), Fintype.card_coe,
    Finset.card_powerset] using hc

end PathPrinting.Blocks.Portal
