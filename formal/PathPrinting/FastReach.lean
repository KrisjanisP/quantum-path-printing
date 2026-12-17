module

public import PathPrinting.FastSuffix

@[expose] public section
noncomputable section
namespace PathPrinting.Plan

variable {P : Pricing} {A : Type} {d b m w : ℕ} {M : Plan P A d} {s t : Register d}

/-- Every completion extends to a trip from the table's initial state
at the original budget. No path to the current register is stored. -/
structure Residual (M : Plan P A d) (b : ℕ) (s : Register d) (m : ℕ) : Prop where
  le : m ≤ b
  valid : M.Viable s m
  lift : ∀ a i n, M.Trip s a i n → ∃ j, M.Trip M.init a (b-m+i) j

theorem Fast.initial {p : Paid A} (h : M.Fast p b) : M.Residual b M.init b := by
  obtain ⟨hs,ha,_⟩ := h (b+1) (by omega)
  exact ⟨le_rfl,⟨_,hs,ha⟩,fun _ _ n t => ⟨n,by simpa using t⟩⟩

theorem Residual.spend (h : M.Residual b s m) (he : M.step s = .spend w t) :
    M.Residual b t (m-w) := by
  obtain ⟨hw,_,hv⟩ := h.valid.spend he
  refine ⟨(Nat.sub_le _ _).trans h.le,hv,fun a i n ht => ?_⟩
  rw [show b-(m-w)+i = b-m+(w+i) by have := h.le; omega]
  exact h.lift a _ _ (.spend he ht)

theorem Residual.ask (h : M.Residual b s m) {Y : Type} {p : PMF Y}
    {ok : P Y p w} {next : Y → Register d} (he : M.step s = .ask p w ok next)
    {i : Y} (hi : i ∈ p.support) : M.Residual b (next i) (m-w) := by
  obtain ⟨hw,_,hv⟩ := h.valid.ask he
  refine ⟨(Nat.sub_le _ _).trans h.le,hv i hi,fun a v n ht => ?_⟩
  rw [show b-(m-w)+v = b-m+(w+v) by have := h.le; omega]
  exact h.lift a _ _ (.ask p ok next i he hi ht)

theorem Residual.halt (h : M.Residual b s m) {a : A} (he : M.step s = .halt a) :
    ∃ n, M.Trip M.init a (b-m) n := by
  simpa only [Nat.add_zero] using h.lift a _ _ (.halt he)

end PathPrinting.Plan
