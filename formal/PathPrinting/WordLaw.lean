module

public import PathPrinting.OnlinePass
public import PathPrinting.UniformRisk
public import PathPrinting.PaidStart

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.CutPlan.Meter

open SimpleGraph Hash SeedWalk Terminal
variable {V A : Type} [Fintype V] [Fintype A] [Nonempty A] {G : SimpleGraph V}
  {Q : CutPlan G} {r L : ℕ} (D : Meter Q r L)
  (cut : A → Q.Seeds) (tag : A → Fin L → Seed r)

/-- Take a uniform word, then measure the corresponding root tests.
The decisions alone, not the exact survival indicators, start the sweep. -/
def word (k T a K M : ℕ) (δ : ℝ) : Paid (List V) :=
  Paid.seq (uniformCall (Fin k → A)) fun w =>
    Paid.seq (rootCall Q (fun i => cut (w i)) D.c T K M δ) fun live =>
      D.sweep T a (fun i => cut (w i)) (fun i => tag (w i)) live

def wordCap (k T K M : ℕ) (δ : ℝ) :=
  let J := clockCap K M
  let n := Terminal.trials (Fin k) J δ
  k*(n*(72*Schedule.tick J)) + (k+1)*D.runCap T

theorem word_cap (k T a K M : ℕ) (δ : ℝ) :
    Paid.Bound (D.word cut tag k T a K M δ) (D.wordCap k T K M δ) := by
  rw [← Nat.zero_add (D.wordCap ..)]
  apply (uniformCall_cap (Fin k → A)).seq
  intro w
  apply (rootCall_cap Q (fun i => cut (w i)) D.c T K M δ).seq
  intro live
  exact D.sweep_cap _ _ _ _ _

variable {D} {k T a K M : ℕ} {δ ε : ℝ}

/-- The measured-controller law. Reliability is needed only for a
uniform word; no transcript of successful hypothetical calls is assumed. -/
theorem Covered.word [NeZero k] (h : D.Covered T a)
    (hne : Q.source ≠ Q.target)
    (ht : 0 < T) (hl : Q.route.length ≤ T) (hu : T ≤ 8*K)
    (hw : Terminal.volume G Q.source D.c ≤ M) (hδ : 0 < δ)
    (hword : retryFailure {u | Q.Accepts (cut u) T}
      {u | Q.Unsafe (cut u) D.f D.c (tag u)} k ≤ ε) :
    let m := Terminal.trials (Fin k) (clockCap K M) δ
    Paid.Meets (D.word cut tag k T a K M δ) (· = Q.route.support)
      ((k:ℝ)*(m*2304*Real.sqrt ((T:ℝ)*Terminal.volume G Q.source D.c)) +
        ((k+1:ℕ):ℝ)*D.allowance)
      (ε + (δ + ((k+1:ℕ):ℝ)*D.passRisk T)) := by
  intro m
  have hr := mul_nonneg (Nat.cast_nonneg (α := ℝ) (k+1)) h.pass_nonneg
  rw [← zero_add ((k:ℝ)*_ + _)]
  apply (uniformCall_good (fun w : Fin k → A =>
    Reliable {u | Q.Accepts (cut u) T} {u | Q.Unsafe (cut u) D.f D.c (tag u)} w)
      hword).seq (add_nonneg hδ.le hr)
  rintro w ⟨j,hj,hp,hs⟩
  apply (rootCall_good h.valid hne (fun i => cut (w i)) D.c h.positive h.ports
    ht hl hu hw δ hδ).seq hr
  intro live htest
  exact h.sweep (τ := fun i => tag (w i)) htest j hj hp hs

end PathPrinting.Forest.CutPlan.Meter
