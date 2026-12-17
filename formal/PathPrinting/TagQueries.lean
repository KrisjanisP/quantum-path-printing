module

public import PathPrinting.Direction

@[expose] public section
noncomputable section

namespace PathPrinting.Forest.Direction

variable {r : ℕ} (T : Direction r)

/-- The ideal answer to a threshold query. -/
def ask (label : Hash.Bits r → Fin (2^r)) (P : Hash.Bits r → Prop) (i : ℕ) : Bool := by
  classical
  exact decide (∃ x, P x ∧ (label x).val < i)

/-- Replies obtained by running the threshold-query binary searches. -/
def answers (s : Hash.Seed r) (j : Fin (r+1)) : Replies where
  first := memberLabel (ask (T.key s j) (· ∈ T.F)) r
  read k := memberLabel (ask T.rank (T.inBucket s j k)) r
  exceptAt k b := memberLabel (ask T.rank
    (fun x => T.inBucket s j k x ∧ (T.rank x).val ≠ b)) r

theorem answers_match (s : Hash.Seed r) (j : Fin (r+1)) :
    T.Matches s j (T.answers s j) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · apply member_correct
    intro i hi
    simp [ask]
  · intro k hk
    apply member_correct
    intro i hi
    simp [ask]
  · intro k hk b hb
    apply member_correct
    intro i hi
    simp [ask]

theorem label_exists {W : Type} (label : W → Fin (2^r)) (P : W → Prop)
    (o : Option ℕ) (h : LabelResult label P o) (x : W) (hx : P x)
    (hmin : ∀ y, P y → (label x).val ≤ (label y).val) :
    o = some (label x).val := by
  cases ho : o with
  | none => exact ((h.1.mp ho) ⟨x, hx⟩).elim
  | some k =>
    obtain ⟨y, hy, hyk, hleast⟩ := h.2 k ho
    have hxy := hmin y hy
    have hyx := hleast x hx
    have hk : k = (label x).val := by omega
    simp [hk]

end PathPrinting.Forest.Direction
