module

public import PathPrinting.RiskProof
public import PathPrinting.PrintRoot

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Scheme.Sound
open SimpleGraph GraphFlow Balls Slots Paid

variable {V I : Type} [Fintype V] [DecidableEq V] {G D : SimpleGraph V} {s t x y : V}
  {p : G.Walk s t} {w : D.Walk x y} {c : V → ℕ} {β μ a M δ ε : ℝ} {C : Scheme}
  {read : Fetch V I} {slots : List I} {K : ℕ}

theorem prints_weighted (h : C.Sound p c β μ a M δ)
    (hw : TrueCall G s t w μ) (hr : Represents D read) (hi : ∀ i, i ∈ slots) :
    let r := C.printer G c slots
    let J := C.price a (Fintype.card V) (G.dist s t) (OnePin.mass (cut G s (weight c)))
    Meets ((r.writer D read).run r.fuel (r.start D x y)) (Delivered D read x y w.length)
      J (C.riskRate δ * J) := by
  have hk := Enough.root h.balance.1 h.balance.2 (h.length hw.witness) (C.mark D x y)
  have ho := h.weighted hi (2*C.depth) hw hr hk
  exact h.prints_of hw (ho.weaken (fun _ _ h' => h')
    (mul_le_mul_of_nonneg_left (h.credit_global hw) h.rate_pos.le))

/-- Convert the unrestricted invoice induction into the stopped,
source-prefixed delivery guarantee. The same public price that bounds
the writes bounds the risk, after normalization by the external fees. -/
theorem root_weighted (h : C.Sound p c β (rootDensity β) a M δ)
    (hb : β ≤ 1) (hk : G.dist s t ≤ K) (hr : Represents G read) (hi : ∀ i, i ∈ slots)
    (he : G.dist s t ≤ C.A.b.n → C.riskRate δ *
      C.price a (Fintype.card V) (G.dist s t) (OnePin.mass (cut G s (weight c))) ≤ ε) :
    p.length = G.dist s t ∧ C.Delivers a G c s t slots read K M ε := by
  have hw := witness_of_count p h.path h.positive h.count (root_density h.positive hb).2.2
  have hc : TrueCall G s t p (rootDensity β) :=
    ⟨le_rfl,hw,p.mapLe le_rfl,by simpa using hw.1,.nil,.nil,by simp⟩
  have hj := h.global hc (Invoice.zero ..)
  exact h.root_of hb hk (mul_nonneg h.rate_pos.le hj)
    (he (hw.1.symm.le.trans (h.length hw))) (fun h' => h.prints_weighted h' hr hi)

end PathPrinting.Electrical.Scheme.Sound
