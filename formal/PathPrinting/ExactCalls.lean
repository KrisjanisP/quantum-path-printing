module

public import PathPrinting.CallTable

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.CutPlan.Answers

open SimpleGraph Hash Direction

variable {V : Type} [Fintype V] {G : SimpleGraph V} {Q : CutPlan G} {r L : ℕ}

/-- An exact label specification, not an implementation or cost bound. -/
def idealLabel (label : V → Fin (2^r)) (P : V → Prop) : Option ℕ := by
  classical
  exact memberLabel (fun t => decide (∃ v, P v ∧ (label v).val < t)) r

theorem idealLabel_correct (label : V → Fin (2^r)) (P : V → Prop) :
    LabelResult label P (idealLabel label P) := by
  classical
  apply member_correct
  intro i hi
  simp

/-- Route-free mathematical answers; no query or running-time claim is made. -/
def ideal (f : V ↪ Bits r) (c : V → ℕ) (τ : Fin L → Seed r) : Answers V r L := by
  classical
  exact {
    first := fun _ K P x y =>
      if h : K.Reachable x y then Forest.scan P (Classical.choice h).bypass else none
    estimate := fun _ _ K x => ∑ z ∈ zone K x, c z
    table := fun _ _ K x u v j b => {
      first := idealLabel (bucketAt f c (τ b) j) (· ∈ far K x u v)
      read := fun k => idealLabel (byRank f)
        (fun y => (bucketAt f c (τ b) j y).val = k ∧ K.Reachable x y)
      exceptAt := fun k b' => idealLabel (byRank f)
        (fun y => ((bucketAt f c (τ b) j y).val = k ∧
          (byRank f y).val ≠ b') ∧ K.Reachable x y) }
    lookup := fun _ K x a => idealLabel (byRank f)
      (fun y => (bucketAt f c (τ a.pos) a.exponent y).val = a.index ∧ K.Reachable x y) }

theorem ideal_correct (hQ : Q.Valid) (σ : Q.Seeds) (f : V ↪ Bits r)
    (c : V → ℕ) (τ : Fin L → Seed r) : (ideal f c τ).Correct σ f c τ := by
  classical
  constructor
  · intro i hi x hx P y q hq
    have h : (Q.graph σ x i).Reachable x y := ⟨q⟩
    have hac : (Q.graph σ x i).IsAcyclic :=
      IsAcyclic.anti (G.deleteEdges_le _) hQ.forest
    have he : (Classical.choice h).bypass = q := Subtype.mk.inj
      (hac.subsingleton_path x y |>.elim ⟨_,(Classical.choice h).bypass_isPath⟩ ⟨q,hq⟩)
    simp only [ideal, dite_eq_left h]
    rw [he]
  · intro k i hi x hx
    simp only [ideal]
    omega
  · intro k i hi x hx u v
    dsimp only
    intro hu hv j b
    exact ⟨idealLabel_correct _ _, fun _ _ => idealLabel_correct _ _,
      fun _ _ _ _ => idealLabel_correct _ _⟩
  · intro i hi x hx a ha
    exact idealLabel_correct _ _

end PathPrinting.Forest.CutPlan.Answers
