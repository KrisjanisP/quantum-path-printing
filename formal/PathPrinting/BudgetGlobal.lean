module

public import PathPrinting.BudgetTrue
public import PathPrinting.BudgetTotal

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Scheme
open SimpleGraph GraphFlow Balls Slots Locality Ten
open scoped BigOperators

def multiplier (C : Scheme) (a : ℝ) :=
  10*Real.sqrt (16*C.R.reach*(2602*C.R.reach/((a/16)*C.R.γ^2))) * C.N^451

variable {V : Type} [Fintype V] {G D : SimpleGraph V} {s t x y : V}
  {p : G.Walk s t} {w : D.Walk x y} {l : List (Visit V)}
  {c : V → ℕ} {β μ a M δ : ℝ} {C : Scheme}

theorem Sound.front_total (h : C.Sound p c β μ a M δ)
    (hw : TrueCall G s t w μ) (ha : Front D x y l) :
    (l.map (C.reserveAt G c a)).sum ≤ C.multiplier a *
      Real.sqrt (G.dist s t * OnePin.mass (cut G s (weight c))) := by
  classical
  obtain ⟨o,ho,hwo⟩ := hw.ambient
  obtain ⟨q,b,e,_,_,hu,J,hJ⟩ := ha.ambient hw.sub hw.witness.1 ho hwo
  let u := (b.append (q.mapLe hw.sub)).append e
  have he := hJ.sum (C.reserveAt G c a)
    (fun I => potential C.N (gauges G c (u.getVert I.left) (u.getVert I.right)
      I.len C.R.reach C.N a)) (by
        intro v _ I _ hv
        simp only [Visit.atSpan] at hv
        simp only [reserveAt, u, hv.1, hv.2.1, hv.2.2])
  rw [← he]
  have hb := global_budget h.room h.path h.positive h.count h.gamma hu
    (weight_nonneg c) hJ.separate (fun I _ => h.room.gauges_ok h.capacity I.pos)
  simpa only [multiplier, hu] using hb

theorem Sound.front_ordinary (h : C.Sound p c β μ a M δ)
    (hw : TrueCall G s t w μ) (ha : Front D x y l) :
    (l.map (C.ordinaryAt G c)).sum ≤
      Real.sqrt (16*C.R.reach*overlap (Fintype.card V) C.R.reach (C.A.P.θ/16) C.R.γ) *
      Real.sqrt (G.dist s t * OnePin.mass (cut G s (weight c))) := by
  classical
  obtain ⟨o,ho,hwo⟩ := hw.ambient
  obtain ⟨q,b,e,_,_,hu,J,hJ⟩ := ha.ambient hw.sub hw.witness.1 ho hwo
  let u := (b.append (q.mapLe hw.sub)).append e
  have he := hJ.sum (C.ordinaryAt G c)
    (fun I => gauge G c (u.getVert I.left) (u.getVert I.right)
      I.len C.R.reach C.A.P.θ) (by
        intro v _ I _ hv
        simp only [Visit.atSpan] at hv
        simp only [ordinaryAt, u, hv.1, hv.2.1, hv.2.2])
  rw [← he]
  obtain ⟨f,hf⟩ := optimum_profiles (σ := C.A.P.θ/16) p h.path h.positive h.count h.room.gamma h.gamma
    u hu h.room.reach (by have := h.fit.precise.pos; positivity)
    (by have := h.fit.precise.small; linarith)
  have hrow : OnSpans u (weight c) C.R.reach C.A.P.θ J.toFinset
      (fun I => gauge G c (u.getVert I.left) (u.getVert I.right)
        I.len C.R.reach C.A.P.θ) :=
    fun I _ => gauge_meter h.capacity I.pos h.room.reach h.fit.precise.pos h.fit.precise.small
  have hs := hrow.global h.room.reach (weight_nonneg c) h.fit.precise.pos hf hJ.separate
  rw [← Real.sqrt_mul (by
    unfold overlap
    have := h.room.gamma
    have := h.fit.precise.pos
    have := h.room.reach
    positivity)]
  apply Real.le_sqrt_of_sq_le
  rw [← hu]
  exact hs.trans_eq (by ring)

end PathPrinting.Electrical.Scheme

