module

public import PathPrinting.LocalCompile
public import PathPrinting.LocalScore

@[expose] public section
noncomputable section
namespace PathPrinting.Deferred.Machine
variable {I A H B C V : Type} [Fintype I] [Fintype B] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (m : Machine I A H B C V)
    (j : ℕ) (o : I → A) (w : List V)

theorem ready {c : C} (hc : m.instruction c = none) (v : Bank I H) :
    (m.press j).fetch o (some c) v = m.fetch o c v := by
  ext i
  simp [Press.fetch,Press.action,press,fetch,hc]

theorem round (t : ℕ) (c : C) (u : List V) (v : Bank I H) :
    (m.press j).back o w (t+1) (some c,u) v =
      (m.following j c).eval u ((m.press j).fetch o (some c) v) ((m.press j).back o w t) := rfl

/-- Every pending local step at a boundary means timeout. Its control
never changes again in the compiled rounds, hence it cannot score. -/
theorem back_expired (t : ℕ) {c : C} {g} (hc : m.instruction c = some g)
    (u : List V) (v : Bank I H) :
    (m.press j).back o w t (some c,u) v = 0 := by
  induction t generalizing v with
  | zero => simp [Press.back,Press.leaf]
  | succ t ih =>
    rw [m.round,following,hc]
    exact (Stage.eval_idle _ _ _ _ ((m.press j).back_zero o w t)).trans (ih _)

theorem back_eq (t : ℕ) : (m.press j).back o w t = m.boundary j o w t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext z v
    rcases z with ⟨_|c,u⟩
    · exact (m.press j).back_stop o w u (t+1) v
    · cases hc : m.instruction c with
      | some g =>
        rw [m.back_expired j o w (t+1) hc]
        exact (m.expired j o w (t+1) (some c,u) v hc).symm
      | none =>
        rw [m.round,m.ready j o hc]
        simp only [following,hc]
        rw [m.assembled j ((m.press j).back_zero o w t),ih]
        simp only [boundary,hc]

theorem success_eq (t : ℕ) :
    m.success j o w t = ∑ b, (m.press j).back o w t ((m.press j).beginAt b)
      ((m.press j).prepare b) := by
  rw [success,← m.back_eq,← m.assembled j ((m.press j).back_zero o w t)]
  simp only [Stage.eval,List.nil_append]
  rfl

theorem success_le (t : ℕ) :
    m.success j o w t ≤ ((m.press j).stream t o w).toReal := by
  rw [m.success_eq]
  exact (m.press j).back_le o w t

end PathPrinting.Deferred.Machine
