module

public import PathPrinting.BudgetCost

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Scheme
open SimpleGraph GraphFlow Balls Slots Paid Ten

variable {V I S : Type} [DecidableEq V] [Fintype V] {G D : SimpleGraph V} {s t x y : V}
  {p : G.Walk s t} {w : D.Walk x y} {c : V → ℕ} {β μ a M δ ε Z : ℝ} {C : Scheme}
  {read : Fetch V I} {r : Runner V I S}

def issue (C : Scheme) (G : SimpleGraph V) (c : V → ℕ) (x y : V) :=
  grant C.P C.A C.N C.B G c x y

/-- Correctness is requested only when the true deficit permits an
abstention, and only for the actual *lower* bound on a measured grant. -/
def Backed (C : Scheme) (G : SimpleGraph V) (c : V → ℕ) (a : ℝ) (D : SimpleGraph V)
    (read : Fetch V I) (x y : V) (r : Runner V I S) (ε : ℝ) :=
  C.mark D x y = true → ∀ X, Readings G (weight c) x y (D.dist x y) C.R.reach C.N a X →
    ∀ m : ℕ, C.B*potential C.N X ≤ m → r.Required D read x y C.ζ m ε

namespace Sound
variable (h : C.Sound p c β μ a M δ) (hw : TrueCall G s t w μ) (he : δ ≤ ε)
include h hw he

theorem funded_at {ρ : ℝ} (hr : C.Backed G c a D read x y r ρ) (hZ : IsResistance D x y Z) :
    C.A.FundedAt G c C.R w read r (C.issue G c x y) (C.ticket G c D x y) Z C.ζ
      (overhead C.P * C.extra G c a D x y) ((C.B+4)*C.extra G c a D x y) ε ρ := by
  intro hg z hz
  have hm : C.mark D x y = true := by
    rw [marked_iff,reserve_eq hZ,← hw.witness.1]
    exact hg.le
  have ho := h.plan.grant_ok h.fit hz hw.source h.mass h.nonneg
  apply (ho.weaken (fun _ _ h' => h') (by gcongr : δ/3 ≤ ε/3)).meets
  rintro m t ⟨X,hX,hl,hu,ht⟩
  rw [hw.witness.1] at hX
  have hb : potential C.N X ≤ C.extra G c a D x y := by
    rw [extra,ite_eq_left hm]
    exact hX.upper h.room
  exact ⟨⟨hu.trans (mul_le_mul_of_nonneg_left hb (by linarith [h.nonneg])),hr hm X hX m hl⟩,
    ht.trans (mul_le_mul_of_nonneg_left hb (overhead_nonneg _))⟩

variable (hr : C.Backed G c a D read x y r (C.A.dryRisk ε))
include hr

theorem funded (hZ : IsResistance D x y Z) :
    C.A.Funded G c C.R w read r (C.issue G c x y) (C.ticket G c D x y) Z C.ζ
      (overhead C.P * C.extra G c a D x y) ((C.B+4)*C.extra G c a D x y) ε :=
  h.funded_at hw he hr hZ

theorem select (hl : 0 < w.length) (hs : Represents D read) :
    Ensures (C.A.online G D c x y C.R read r (C.issue G c x y))
      (fun z t => Chosen D x y C.R z ∧ t + (1+(C.fee:ℝ)) ≤ C.charge G c a D x y) ε := by
  obtain ⟨Z,hZ,hi⟩ := h.inspect hw hl he
  have hh := h.extra_nonneg hw hl
  have hp := h.risk.trans_le he
  have hb := h.nonneg
  have ha := Kit.race_meets hp h.cutoff.2.1 h.gap hs hZ
    (mul_nonneg (overhead_nonneg C.P) hh) (mul_nonneg (by positivity) hh)
    (h.funded hw he hr hZ) hi
  rw [Kit.online_eq]
  apply le_trans _ ha
  apply Confidence.miss_mono
  rintro z ⟨hz,ht⟩
  exact ⟨hz,(add_le_add_left ht _).trans (h.charge_le hw hl)⟩

end Sound
end PathPrinting.Electrical.Scheme
