module

public import PathPrinting.PayAllow

@[expose] public section
noncomputable section
namespace PathPrinting.Scribe.Payable

variable {V S : Type} {k : ℕ} {Q : Pricing} {step : Scribe V S} {ok : S → Prop}

theorem execute_scaled (h : Payable Q k step ok) (hk : 0 < k) {r : Timed Q V S}
    (hl : ∀ x, ok x → ∀ m, (r x m).law = (Paid.stretch k (step x)).timeout m) :
    ∀ n x, ok x → ∀ m, execute r n x (k*m) = Paid.stretch k (step.limited n x m) := by
  intro n
  induction n with
  | zero =>
    intro x hx m
    simp [execute, limited, Paid.stretch, Paid.ret, PMF.pure_map]
  | succ n ih =>
    intro x hx m
    rw [execute, hl x hx, Paid.stretch_timeout hk, limited]
    conv_lhs => unfold Paid.stretch
    conv_rhs => unfold Paid.stretch
    rw [PMF.bind_map, PMF.map_bind]
    apply Paid.bind_support
    intro z hz
    rcases z with ⟨_ | (b | ⟨v,y⟩),t⟩
    · simp [PMF.pure_map]
    · simp [PMF.pure_map]
    · dsimp only [Function.comp_def, Prod.fst, Prod.snd]
      rw [← Nat.mul_sub, ih y (h.next hx hz)]
      simp [Paid.stretch, PMF.map_comp, Function.comp_def, Nat.mul_add]

theorem timed (h : Payable Q k step ok) (hk : 0 < k) :
    ∃ r : Timed Q V S, (∀ x m, (r x m).Within m) ∧
      ∀ n x, ok x → ∀ m, execute r n x (k*m) = Paid.stretch k (step.limited n x m) := by
  obtain ⟨r, hw, hl⟩ := h.compile
  exact ⟨r,hw,h.execute_scaled hk hl⟩

end PathPrinting.Scribe.Payable
