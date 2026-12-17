module

public import PathPrinting.RiskBranch

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Scheme
open SimpleGraph GraphFlow Paid Ten

variable {V I : Type} [Fintype V] {G D : SimpleGraph V} {s t x y : V}
  {p : G.Walk s t} {w : D.Walk x y} {c : V → ℕ} {β μ a M δ : ℝ} {C : Scheme}
  {read : Fetch V I} {k n : ℕ} {slots : List I} {F : Script.Maker V I}

def allowance (C : Scheme) (G : SimpleGraph V) (c : V → ℕ) (a δ : ℝ)
    (D : SimpleGraph V) (x y : V) :=
  C.riskRate δ * C.credit G c a D x y

namespace Sound
variable (h : C.Sound p c β μ a M δ)
include h

theorem allowance_nonneg (hw : TrueCall G s t w μ) :
    0 ≤ C.allowance G c a δ D x y :=
  mul_nonneg h.rate_pos.le (h.credit_nonneg hw)

variable [DecidableEq V]

theorem backed_weighted (hw : TrueCall G s t w μ) (hl : 0 < w.length) (hr : Represents D read)
    (hk : Enough C.R w.length (C.mark D x y) (k+1))
    (hf : ∀ D read x y, (F D read x y).Fits n)
    (ih : C.CompleteAt G s t c μ a k F (C.allowance G c a δ)) :
    C.Backed G c a D read x y (Script.runner F n C.fee)
      (C.riskRate δ * (C.B*C.extra G c a D x y)) := by
  apply h.backed_of hw hl hr hk hf
  intro D' q read' hq hr' hk' hl' he hs X hx hb
  exact (ih hq hr' hk').weaken (fun _ _ h' => h')
    (mul_le_mul_of_nonneg_left (h.credit_dry hw hq hl' he hs hx hb) h.rate_pos.le)

theorem choose_weighted {S : Type} {r : Runner V I S} (hw : TrueCall G s t w μ)
    (hl : 0 < w.length) (hr : Represents D read) (hi : ∀ i, i ∈ slots)
    (hf : C.Backed G c a D read x y r (C.riskRate δ * (C.B*C.extra G c a D x y))) :
    Ensures (C.choose G c slots D read x y r) (fun z t =>
      (∃ b, z = some b ∧ read b.src b.slot = some b.dst ∧ Split D x y C.R (b.src,b.dst)) ∧
      t + (1+(C.fee:ℝ)) ≤ C.charge G c a D x y) (C.riskRate δ * C.charge G c a D x y) := by
  obtain ⟨Z,hZ,hi'⟩ := h.inspect hw hl le_rfl
  have hh := h.extra_nonneg hw hl
  have hρ := mul_nonneg h.rate_pos.le (mul_nonneg h.nonneg hh)
  have hb := h.nonneg
  have ha := Kit.race_split h.risk hρ h.cutoff.2.1 h.gap hr hZ
    (mul_nonneg (overhead_nonneg C.P) hh) (mul_nonneg (by positivity) hh)
    (h.funded_at hw le_rfl hf hZ) hi'
  rw [choose,Kit.online_eq]
  refine Ensures.send (P := fun z t =>
    Chosen D x y C.R z ∧ t + (1+(C.fee:ℝ)) ≤ C.charge G c a D x y) ?_
    (fun _ _ ht => ⟨ht.1.locate_ok hr hi,ht.2⟩)
  apply le_trans _ (le_trans ha (h.risk_charge hw hl))
  apply Confidence.miss_mono
  rintro z ⟨hz,ht⟩
  exact ⟨hz,(add_le_add_left ht _).trans (h.charge_le hw hl)⟩

/-- First-error induction with an invoice-dependent allowance. Each
successful choice leaves enough for both ordinary children, whatever
the chosen split. Speculative attempts require only verifier soundness. -/
theorem weighted (hi : ∀ i, i ∈ slots) (k : ℕ) :
    C.CompleteAt G s t c μ a k (C.build G c slots k) (C.allowance G c a δ) := by
  induction k with
  | zero =>
    intro D x y w read hw _ hk
    have he : x = y := Walk.eq_of_length_eq_zero hk.zero
    subst y
    rw [build_self,Script.eval,hk.zero]
    apply ensures_ret _ (h.allowance_nonneg hw)
    exact ⟨⟨rfl,.nil,rfl,.nil _⟩,by simpa using Invoice.zero C G D c a x x⟩
  | succ k ih =>
    intro D x y w read hw hr hk
    by_cases hxy : x = y
    · subst y
      have he : w.length = 0 := hw.witness.1.trans D.dist_self
      rw [build_self,Script.eval,he]
      apply ensures_ret _ (h.allowance_nonneg hw)
      exact ⟨⟨rfl,.nil,rfl,.nil _⟩,by simpa using Invoice.zero C G D c a x x⟩
    have hl : 0 < w.length := by
      rw [hw.witness.1]
      exact Nat.pos_of_ne_zero (dist_ne_zero_iff_ne_and_reachable.mpr ⟨hxy,w.reachable⟩)
    have hback := h.backed_weighted hw hl hr hk (C.build_fits G c slots k) ih
    have hchoose := h.choose_weighted hw hl hr hi hback
    have hfee := h.invoice_le hw (Invoice.single C G c a (hw.witness.1 ▸ hl : 0 < D.dist x y))
    have hleft := mul_nonneg h.rate_pos.le (sub_nonneg.mpr hfee)
    simp only [build,ite_eq_right hxy,Script.eval]
    refine Ensures.weaken ?_ (fun _ _ h' => h') (le_of_eq
      (show C.riskRate δ * C.charge G c a D x y +
        C.riskRate δ * (C.credit G c a D x y - C.charge G c a D x y) =
        C.allowance G c a δ D x y by unfold allowance; ring))
    apply hchoose.seq hleft
    rintro z T ⟨⟨b,rfl,hb,hs⟩,ht⟩
    have hpair := h.descend_at hw hr hl hk ih hb hs ht (fun h' => h.allowance_nonneg h')
    apply hpair.weaken (fun _ _ h' => h')
    rw [allowance,allowance,← mul_add]
    exact mul_le_mul_of_nonneg_left (h.credit_split hw hl hs) h.rate_pos.le

end Sound
end PathPrinting.Electrical.Scheme
