module

public import PathPrinting.WordLaw

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.CutPlan.Meter

open SimpleGraph Hash Terminal
variable {V : Type} [Fintype V] {G : SimpleGraph V} {Q : CutPlan G}
  {r L : ℕ} (D : Meter Q r L)

/-- Test the root of just this trial. Rehearsal has no output channel
back to the caller other than its acceptance bit. -/
def trial (T a K M : ℕ) (δ : ℝ) : Paid Bool :=
  Paid.seq (rootCall Q (fun _ : Fin 1 => D.σ) D.c T K M δ) fun live =>
    if live 0 then Paid.send (D.run T a false) Prod.fst else Paid.ret false

variable {D} {T a K M : ℕ} {δ : ℝ}

def rootPrice (T K M W : ℕ) (δ : ℝ) : ℝ :=
  (Terminal.trials (Fin 1) (clockCap K M) δ : ℝ) * 2304 * Real.sqrt ((T:ℝ)*W)

theorem rootPrice_nonneg (T K M W : ℕ) (δ : ℝ) : 0 ≤ rootPrice T K M W δ := by
  unfold rootPrice
  positivity

theorem Covered.ready (h : D.Covered T a)
    {σ : Q.Seeds} {τ : Fin L → Seed r} (hs : ¬ Q.Unsafe σ D.f D.c τ) (hr : Q.rootOK σ) :
    (D.reload σ τ).Ready ∧ Protected D.f D.c T a σ τ := by
  have safe : Q.Safe σ := by_contra fun hn => hs ⟨hr,.inl hn⟩
  have tags : Q.Tagged σ D.f D.c τ := by_contra fun hn => hs ⟨hr,.inr hn⟩
  exact ⟨⟨⟨h.valid,hr,safe,h.last,h.positive,tags⟩,h.ports,h.total,h.positions,h.risk⟩,
    h.protect hr safe tags⟩

theorem Covered.trial (h : D.Covered T a) (hne : Q.source ≠ Q.target)
    (ht : 0 < T) (hl : Q.route.length ≤ T) (hu : T ≤ 8*K)
    (hw : volume G Q.source D.c ≤ M) (hδ : 0 < δ)
    (σ : Q.Seeds) (τ : Fin L → Seed r) (hs : ¬ Q.Unsafe σ D.f D.c τ) :
    Paid.Meets ((D.reload σ τ).trial T a K M δ) (fun b => b = true ↔ Q.Accepts σ T)
      (rootPrice T K M (volume G Q.source D.c) δ + D.allowance) (δ + D.passRisk T) := by
  have hg := rootCall_good h.valid hne (fun _ : Fin 1 => σ) D.c h.positive h.ports
    ht hl hu hw δ hδ
  simp only [Nat.cast_one,one_mul] at hg
  apply hg.seq h.pass_nonneg
  intro live htest
  by_cases hb : live 0 = true
  · rw [ite_eq_left hb]
    have hr := (htest 0).mp hb
    obtain ⟨ready,pr⟩ := h.ready hs hr
    apply (ready.run pr false).send
    intro w hw'
    exact hw'.1.trans ⟨fun h => ⟨hr,h⟩, fun h => h.2⟩
  · rw [ite_eq_right hb]
    apply Paid.ret_meets _ D.allowance_nonneg h.pass_nonneg
    exact iff_of_false (by decide) (fun h => hb ((htest 0).mpr h.1))

end PathPrinting.Forest.CutPlan.Meter
