module

public import PathPrinting.RiskCharge
public import PathPrinting.PrintBudget

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Scheme
open SimpleGraph GraphFlow Balls Slots Ten

variable {V : Type} [Fintype V] {G D : SimpleGraph V} {s t x y u v : V}
  {p : G.Walk s t} {w : D.Walk x y} {c : V → ℕ} {β μ a M δ T : ℝ} {C : Scheme}

/-- A proof-side ceiling, independent of all future measurements. The two
prefixes need not be simultaneously attainable. Their separate upper
bounds and closure under grafting are sufficient. -/
def credit (C : Scheme) (G : SimpleGraph V) (c : V → ℕ) (a : ℝ)
    (D : SimpleGraph V) (x y : V) :=
  sSup {t : ℝ | C.Invoice G c a D x y t}

theorem credit_le (ht : ∀ t, C.Invoice G c a D x y t → t ≤ T) :
    C.credit G c a D x y ≤ T :=
  csSup_le ⟨0,Invoice.zero ..⟩ ht

def riskRate (C : Scheme) (δ : ℝ) := δ / C.weightFee

theorem weight_pos (C : Scheme) : 0 < C.weightFee := by
  unfold weightFee
  positivity

namespace Sound
variable (h : C.Sound p c β μ a M δ)
include h

theorem rate_pos : 0 < C.riskRate δ := div_pos h.risk C.weight_pos

theorem invoice_le (hw : TrueCall G s t w μ) (ht : C.Invoice G c a D x y T) :
    T ≤ C.credit G c a D x y :=
  le_csSup ⟨_,fun _ hi => h.global hw hi⟩ ht

theorem credit_nonneg (hw : TrueCall G s t w μ) : 0 ≤ C.credit G c a D x y :=
  h.invoice_le hw (Invoice.zero ..)

theorem credit_global (hw : TrueCall G s t w μ) :
    C.credit G c a D x y ≤
      C.price a (Fintype.card V) (G.dist s t) (OnePin.mass (cut G s (weight c))) :=
  credit_le fun _ hi => h.global hw hi

/-- At any valid split, one and the same residual covers the sum of
the two children's ceilings. Neither supremum has to be attained. -/
theorem credit_split (hw : TrueCall G s t w μ) (hl : 0 < w.length)
    (hs : Split D x y C.R (u,v)) :
    C.credit G c a (D.deleteEdges {s(u,v)}) x u +
      C.credit G c a (D.deleteEdges {s(u,v)}) v y ≤
      C.credit G c a D x y - C.charge G c a D x y := by
  apply (le_sub_iff_add_le).mp
  apply credit_le
  intro L hL
  rw [le_sub_comm]
  apply credit_le
  intro H hH
  have hsum := h.invoice_le hw (Invoice.join hs (hw.witness.1 ▸ hl) hL hH le_rfl)
  linarith only [hsum]

theorem credit_dry (hw : TrueCall G s t w μ) {D' : SimpleGraph V} {q : D'.Walk x y}
    (hq : TrueCall G s t q μ) (hl : 0 < q.length) (he : q.length = w.length)
    (hs : reserve D' x y ≤ C.ζ*q.length) {X : Fin 10 → ℝ}
    (hx : Readings G (weight c) x y q.length C.R.reach C.N a X)
    (hb : C.mark D x y = true) :
    C.credit G c a D' x y ≤ C.B*C.extra G c a D x y := by
  have hu : C.credit G c a D' x y ≤ C.B*potential C.N X :=
    credit_le fun _ hi => h.within hq hl hx hs hi
  rw [extra,ite_eq_left hb]
  rw [he,hw.witness.1] at hx
  exact hu.trans (mul_le_mul_of_nonneg_left (hx.upper h.room) h.nonneg)

/-- Both inspection and grant calibration are local expenses. The two
dry runs per occurrence are paid at their common deterministic ceiling. -/
theorem risk_charge (hw : TrueCall G s t w μ) (hl : 0 < w.length) :
    let ρ := C.riskRate δ * (C.B*C.extra G c a D x y)
    δ/3 + (δ/3 + C.A.b.count*(ρ+ρ)) ≤ C.riskRate δ * C.charge G c a D x y := by
  have hfee : C.riskRate δ * C.weightFee = δ := div_mul_cancel₀ _ C.weight_pos.ne'
  have ht := mul_le_mul_of_nonneg_left (h.charge_floor hw hl) h.rate_pos.le
  dsimp only
  linarith only [hfee,ht,h.risk]

end Sound
end PathPrinting.Electrical.Scheme
