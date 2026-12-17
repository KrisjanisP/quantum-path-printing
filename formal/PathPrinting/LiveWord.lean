module

public import PathPrinting.FreshRetry
public import PathPrinting.PairTrial
public import PathPrinting.BlindWalk

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.CutPlan.Meter

open SimpleGraph Hash SeedWalk Terminal
variable {V A : Type} [Fintype V] [Fintype A] [Nonempty A] {G : SimpleGraph V}
  {Q : CutPlan G} {r L : ℕ} (D : Meter Q r L)
  (cut : A → Q.Seeds) (tag : A → Fin L → Seed r)

def online (k T a K M : ℕ) (δ : ℝ) : Paid (List V) :=
  freshTrials (fun z => (D.reload (cut z) (tag z)).trial T a K M δ)
    (fun z => (D.reload (cut z) (tag z)).emit T a) [] k

theorem reindex_online (q : G.Walk Q.source Q.target) (k T a K M : ℕ) (δ : ℝ) :
    (D.reindex q).online cut tag k T a K M δ = D.online cut tag k T a K M δ := by
  have hr (z : A) (b : Bool) :
      ((D.reindex q).reload (cut z) (tag z)).run T a b = (D.reload (cut z) (tag z)).run T a b :=
    (D.reload (cut z) (tag z)).reindex_run q T a b
  simp only [online,trial,emit,hr]
  rfl

variable {D} {k T a K M : ℕ} {δ ε : ℝ}

theorem Covered.online (h : D.Covered T a) (hne : Q.source ≠ Q.target)
    (ht : 0 < T) (hl : Q.route.length ≤ T) (hu : T ≤ 8*K)
    (hw : volume G Q.source D.c ≤ M) (hδ : 0 < δ)
    (hword : retryFailure {u | Q.Accepts (cut u) T}
      {u | Q.Unsafe (cut u) D.f D.c (tag u)} k ≤ ε) :
    Paid.Meets (D.online cut tag k T a K M δ) (· = Q.route.support)
      ((k:ℝ)*rootPrice T K M (volume G Q.source D.c) δ + ((k+1:ℕ):ℝ)*D.allowance)
      (ε + ((k:ℝ)*δ + ((k+1:ℕ):ℝ)*D.passRisk T)) := by
  have hg := fresh_good
    (test := fun z => (D.reload (cut z) (tag z)).trial T a K M δ)
    (emit := fun z => (D.reload (cut z) (tag z)).emit T a)
    (out := Q.route.support) (v := D.allowance)
    (add_nonneg (rootPrice_nonneg T K M (volume G Q.source D.c) δ) D.allowance_nonneg)
    (add_nonneg hδ.le h.pass_nonneg) h.pass_nonneg
    (fun z hs => h.trial hne ht hl hu hw hδ (cut z) (tag z) hs)
    (fun z hs hz => by
      obtain ⟨ready,pr⟩ := h.ready (σ := cut z) (τ := tag z) hs hz.1
      exact ready.emit pr hz.2)
    [] hword
  apply hg.weaken (fun _ hz => hz) <;> push_cast <;> exact le_of_eq (by ring)

end PathPrinting.Forest.CutPlan.Meter
