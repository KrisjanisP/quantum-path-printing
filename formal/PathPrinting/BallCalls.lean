module

public import PathPrinting.BallPick

@[expose] public section
noncomputable section
namespace PathPrinting.Balls
open SimpleGraph GraphFlow Slots Paid Confidence
open scoped GraphFlow

variable {V D : Type} [Fintype V] [Fintype D] {G : SimpleGraph V} {s t x y : V}
  {p : G.Walk s t} {b A i j n : ℕ} {α γ H J ε τ δ ρ : ℝ} {c : V → ℝ}
  {probe : Probe V} {endpoint : G.edgeSet → V}

/-- Every call has an invoice limit. Its estimate is needed only for
pins in the calibrated ball, even for an adaptively chosen deletion. -/
def Probed (probe : Probe V) (G : SimpleGraph V) (x : V) (H ε τ ρ : ℝ) :=
  ∀ D ≤ G, ∀ u v, Meets (probe D u v)
    (fun a => ClockReuse.Ball G x u (16*H) → ClockReuse.Ball G x v (16*H) →
      Accurate D u v H ε a) τ ρ

def examine (G : SimpleGraph V) (x y : V) (b A : ℕ) (γ J : ℝ) (c : V → ℝ)
    (endpoint : G.edgeSet → V) (probe : Probe V) : Option G.edgeSet → Paid (Check V)
  | none => ret (emptyCheck x)
  | some e => inspect G x y (endpoint e) b A γ J c probe

def survey (G : SimpleGraph V) (x y : V) (b A : ℕ) (γ J : ℝ) (c : V → ℝ)
    (endpoint : G.edgeSet → V) (probe : Probe V)
    (row : Paid (Fin n → Option G.edgeSet)) : Paid (Finset V) :=
  row.seq fun d =>
    (collect n (fun l => examine G x y b A γ J c endpoint probe (d l))).send
      (pick G x b A γ J c d)

theorem Window.examine (W : Window p b A α i j x y) (S : Scale γ ((j-i : ℕ):ℝ) H)
    (hend : ∀ e, endpoint e ∈ e.val) (hp : Probed probe G x H ε τ ρ)
    (ht : 0 ≤ τ) (hr : 0 ≤ ρ) (o : Option G.edgeSet) :
    Meets (Balls.examine G x y b A γ J c endpoint probe o)
      (fun r => ∀ e, o = some e → r.Sound G x y b A γ H J ε c e) (3*τ) (3*ρ) := by
  have hH := W.length_pos.trans_le S.lower
  have hx : ClockReuse.Ball G x x (16*H) := clockBall_iff.mpr ⟨.rfl,by simp; positivity⟩
  obtain ⟨hc,hd⟩ := W.clock_end S.lower
  have hy : ClockReuse.Ball G x y (16*H) := clockBall_iff.mpr ⟨hc,by linarith⟩
  cases o with
  | none => exact ret_meets (by simp) (by positivity) (by positivity)
  | some e =>
    simp only [Balls.examine,Option.some.injEq,forall_eq']
    apply inspect_spec (hend e) ht hr
    · exact (hp G le_rfl _ _).weaken (fun _ h => h hx) le_rfl le_rfl
    · exact (hp G le_rfl _ _).weaken (fun _ h => h hy) le_rfl le_rfl
    · exact (hp _ (G.deleteEdges_le _) _ _).weaken (fun _ h => h hx hy) le_rfl le_rfl

/-- Joint selection guarantee for a measured row followed by conditional
balance and deletion probes. A null is never examined as an edge. -/
theorem Window.survey (W : Window p b A α i j x y) (S : Scale γ ((j-i : ℕ):ℝ) H)
    (hu : γ ≤ threshold b A α) (tol : Tolerance α γ ε) (hc : Room G x c H J)
    (hend : ∀ e, endpoint e ∈ e.val) (hp : Probed probe G x H ε τ ρ)
    (ht : 0 ≤ τ) (hr : 0 ≤ ρ)
    {row : Paid (Fin n → Option G.edgeSet)} {t : ℝ}
    (hd : Meets row (Covers p b i j) t δ) :
    Meets (Balls.survey G x y b A γ J c endpoint probe row)
      (Divider p b A i j (fraction γ)) (t+n*(3*τ)) (δ+n*(3*ρ)) := by
  apply hd.seq (by positivity)
  intro d hh
  have hm := collect_meets (by positivity : 0 ≤ 3*ρ)
    (fun l => Balls.examine G x y b A γ J c endpoint probe (d l))
    (fun l r => ∀ e, d l = some e → r.Sound G x y b A γ H J ε c e)
    (fun l => W.examine S hend hp ht hr _)
  exact hm.send (fun _ h => W.pick S hu tol hc hh h)

end PathPrinting.Balls
