module

public import PathPrinting.TimedDraw
public import PathPrinting.RequestTrace

@[expose] public section
noncomputable section

namespace PathPrinting.Recipe

def Positive {P : Pricing} {X : Type} : Recipe P X → Prop
  | .stop _ => True
  | .reserve _ t => Positive t
  | .ask _ w _ k => 0 < w ∧ ∀ b, Positive (k b)

theorem Branch.count_zero {P : Pricing} {X : Type} {r : Recipe P X}
    {x : X} {l : List ℕ} {w : ℕ} (h : Branch r x l w) (hp : r.Positive) :
    l.count 0 = 0 := by
  induction h with
  | stop => rfl
  | reserve w h ih => exact ih hp
  | ask p w ok k b h ih =>
    simp [Nat.ne_of_gt hp.1, ih (hp.2 b)]

theorem tally_positive {P : Pricing} {X : Type} {p : PMF Bool} {w n : ℕ}
    (ok : P Bool p w) (hw : 0 < w) (f : ℝ → Recipe P X)
    (hf : ∀ z, (f z).Positive) (k : ℕ) (a : Fin (n+1)) (h : a.val+k ≤ n) :
    (tally ok n f k a h).Positive := by
  induction k generalizing a with
  | zero => exact hf _
  | succ k ih =>
    exact ⟨hw, fun b => ih _ _⟩

end PathPrinting.Recipe

namespace PathPrinting.Forest

theorem TallyCode.lower_positive {V A X : Type} [Fintype V] [Fintype A] [Nonempty A]
    (t : TallyCode V X) : (t.lower A).Positive := by
  induction t with
  | stop => trivial
  | reserve w t ih => exact ih
  | edge Q i f ih => exact ⟨(Pulse.edge Q i).positive, ih⟩
  | row p n w ok f ih =>
    exact Recipe.tally_positive (.read ok) ok.positive _ ih _ _ _

theorem Head.one_seed {V A X : Type} [Fintype V] [Fintype A] [Nonempty A]
    {t : Head V A X} {x : X} {l : List ℕ} {w : ℕ}
    (h : t.lower.Branch x l w) : l.count 0 ≤ 1 := by
  cases t with
  | plain t =>
    have hz := h.count_zero (TallyCode.lower_positive t)
    omega
  | draw k =>
    cases h with
    | ask p w ok f b h =>
      have hz := h.count_zero (TallyCode.lower_positive (k b))
      simp [hz]

end PathPrinting.Forest
