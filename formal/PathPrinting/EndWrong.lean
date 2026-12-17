module

public import PathPrinting.EndTest

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph GraphFlow Confidence

variable {V S : Type} [Fintype V] {G : SimpleGraph V} {x y u v : V}
  {p : G.Walk x y} {e : G.edgeSet} {γ d δ : ℝ}

def lastCall (last : V × V → PMF (Option (V × V))) :
    Option (V × V) → PMF (Option (V × V))
  | none => PMF.pure none
  | some a => last a

def oneRun (u : V) (loop : PMF (Option (V × V)))
    (last : V × V → PMF (Option (V × V))) (read : V × V → PMF (ℝ × ℝ)) :=
  (loop.bind (lastCall last)).bind (decidePair u read)

/-- In the paper d here is the fixed ratio b₁γ/(2D₀), not the
distance. Keep the two interval tests separate from their repetition. -/
def rejectRate (γ d : ℝ) := (passageRate γ d)^2 / 2

theorem reject_wrong (S : Type) (hp : p.IsPath) (he : e.val = s(u,v))
    (adj : G.Adj u v) (hw : ¬ adj.toWalk.IsSubwalk p)
    {go : V × V → Bool} {loop : PMF (Option (V × V))}
    (hl : miss loop (stopped go (truePair p) True) ≤ 1/4)
    {last : V × V → PMF (Option (V × V))}
    (ht : ∀ a, truePair p a → go a = false → LastStep p S γ d a (last a))
    (hd : 0 ≤ d) (hc : (passageRate γ d)^2 ≤ 1)
    {read : V × V → PMF (ℝ × ℝ)} (hr : EndSound p e u read δ)
    (hδ : 0 ≤ δ) (hu : δ ≤ 1/3) :
    rejectRate γ d ≤ chance (oneRun u loop last read) {false} := by
  have hl' : 3/4 ≤ chance loop {a | stopped go (truePair p) True a} := by
    linarith [chance_good hl]
  have hj : 3/4*(passageRate γ d)^2 ≤ chance (loop.bind (lastCall last)) (stillTrue p) := by
    apply (mul_le_mul_of_nonneg_right hl' (sq_nonneg _)).trans
    apply chance_bind_lower _ _ _ _ (sq_nonneg _)
    rintro (_|a) ha
    · rw [lastCall,chance,PMF.toOuterMeasure_pure_apply]
      have hn : none ∈ stillTrue p := by simp [stillTrue]
      simpa [hn] using hc
    · exact (ht a ha.1 ha.2).recover ha.1 hd hc
  have hm := chance_bind_lower (loop.bind (lastCall last)) (decidePair u read)
    (stillTrue p) {false} (show 0 ≤ 1-δ by linarith) (hr.reject hp he adj hw hδ)
  apply le_trans _ hm
  unfold rejectRate
  have hnon := sq_nonneg (passageRate γ d)
  exact le_trans (by linarith) (mul_le_mul hj (show 2/3 ≤ 1-δ by linarith)
    (by norm_num) ENNReal.toReal_nonneg)

end PathPrinting.Electrical
