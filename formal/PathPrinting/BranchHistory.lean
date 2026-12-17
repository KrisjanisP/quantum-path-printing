module

public import PathPrinting.BranchKraus

@[expose] public section
noncomputable section
namespace PathPrinting.Deferred.Press
variable {I A H B C V : Type} [Fintype I] [Fintype B]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (p : Press I A H B C V)
    {t : ℕ}

def probe (o : I → A) (v : Log B t → Bank I H) (l : Log B t) : Bank I H :=
  p.fetch o (p.record l).1 (v l)

def expand (v : Log B t → Bank I H) (l : Log B (t+1)) : Bank I H :=
  p.operator (p.record (older l)).1 (l 0) (v (older l))

theorem expand_inner (v u : Log B t → Bank I H) :
    ∑ l, inner ℂ (p.expand v l) (p.expand u l) = ∑ l, inner ℂ (v l) (u l) := by
  have he := log_sum (fun (l : Log B t) b =>
    inner ℂ (p.operator (p.record l).1 b (v l)) (p.operator (p.record l).1 b (u l)))
  exact he.trans (Finset.sum_congr rfl fun l _ => p.conserve _ _ _)

/-- Unnormalized selective states. Histories with identical classical
control and identical printed output still contribute separately. -/
def branch (o : I → A) : (t : ℕ) → Log B t → Bank I H
  | 0 => fun l => p.prepare (l 0)
  | t+1 => p.expand (p.probe o (branch o t))

theorem total (o : I → A) (t : ℕ) : ∑ l, ‖p.branch o t l‖^2 = 1 := by
  induction t with
  | zero => exact (log_zero (fun b => ‖p.prepare b‖^2)).trans p.normalized
  | succ t ih =>
    have he := p.expand_inner (p.probe o (p.branch o t)) (p.probe o (p.branch o t))
    simp only [probe,p.fetch_inner] at he
    have h := congrArg Complex.re he
    rw [Complex.re_sum,Complex.re_sum] at h
    change (∑ l, RCLike.re (inner ℂ (p.branch o (t+1) l) (p.branch o (t+1) l))) =
      ∑ l, RCLike.re (inner ℂ (p.branch o t l) (p.branch o t l)) at h
    simpa only [inner_self_eq_norm_sq,ih] using h

end PathPrinting.Deferred.Press
