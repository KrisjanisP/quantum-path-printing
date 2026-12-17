module

public import PathPrinting.NeighborInspect

@[expose] public section
noncomputable section
namespace PathPrinting.Balls
open SimpleGraph Paid
open scoped GraphFlow

variable {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V} {c : V → ℕ}
  {B : Bank V c} {n : ℕ} {J T : ℝ}

/-- Repeat the guarded search only for the winning occurrence. -/
def pickSlots (B : Bank V c) (r : ℕ) (G : SimpleGraph V) (x : V)
    (b A : ℕ) (γ J : ℝ) (d : Fin n → Option G.edgeSet) (u : Fin n → Check V) :
    Paid (Finset V) := by
  classical
  let q := pad (emptyCheck x) u
  let wins := (kept (pad none d) q γ n).filter (fun l => Wins (pad none d) q γ n l)
  exact if h : wins.Nonempty then
    (watch B r A J (q (wins.min' h)).center (coreRadius b)).send (fun a => a.getD ∅)
  else ret ∅

theorem CoversGraph.pickSlots (h : CoversGraph B G) (r : ℕ) (x : V)
    (b A : ℕ) (γ : ℝ) (hJ : 0 ≤ J) (hT : J ≤ T)
    (d : Fin n → Option G.edgeSet) (u : Fin n → Check V) :
    Meets (Balls.pickSlots B r G x b A γ J d u)
      (fun Z => Z = pick G x b A γ J (weight c) d u)
      (searches A (coreRadius b)*(10*r*T)) (searches A (coreRadius b)*(3/4:ℝ)^r) := by
  classical
  have ht := hJ.trans hT
  have hn := searches_nonneg A (coreRadius b)
  unfold Balls.pickSlots pick
  dsimp only
  split
  · apply (h.watch_spec r A _ _ hJ hT).send
    rintro a rfl
    rfl
  · exact ret_meets rfl (by positivity) (by positivity)

def surveySlots (B : Bank V c) (r : ℕ) (G : SimpleGraph V) (x y : V)
    (b A : ℕ) (γ J : ℝ) (endpoint : G.edgeSet → V) (probe : Probe V)
    (row : Paid (Fin n → Option G.edgeSet)) : Paid (Finset V) :=
  row.seq fun d =>
    (collect n (fun i => examineSlots B r G x y b A γ J endpoint probe (d i))).seq
      (pickSlots B r G x b A γ J d)

def surveyCalls (b A n : ℕ) := n*checkCalls b A + searches A (coreRadius b)

theorem surveyCalls_nonneg (b A n : ℕ) : 0 ≤ surveyCalls b A n := by
  unfold surveyCalls checkCalls searches
  positivity

theorem Window.surveySlots {s t x y : V} {p : G.Walk s t} {b A i j : ℕ}
    {α γ H ε ρ δ u : ℝ} {probe : Probe V} {endpoint : G.edgeSet → V}
    (W : Window p b A α i j x y) (S : Scale γ ((j-i : ℕ):ℝ) H)
    (h : CoversGraph B G) (r : ℕ) (hu : γ ≤ threshold b A α) (tol : Tolerance α γ ε)
    (hc : Room G x (weight c) H J) (hend : ∀ e, endpoint e ∈ e.val)
    (hp : Probed probe G x H ε T ρ) (hJ : 0 ≤ J) (hT : J ≤ T) (hr : 0 ≤ ρ)
    {row : Paid (Fin n → Option G.edgeSet)} (hd : Meets row (Covers p b i j) u δ) :
    Meets (Balls.surveySlots B r G x y b A γ J endpoint probe row)
      (Divider p b A i j (fraction γ))
      (u + (n*(3*T) + surveyCalls b A n*(10*r*T)))
      (δ + (n*(3*ρ) + surveyCalls b A n*(3/4:ℝ)^r)) := by
  have hn := surveyCalls_nonneg b A n
  have hh : 0 ≤ checkCalls b A := by unfold checkCalls searches; positivity
  have hm := searches_nonneg A (coreRadius b)
  apply hd.seq (by positivity)
  intro d hcov
  have he := collect_meets (by positivity : 0 ≤ checkCalls b A * (3/4:ℝ)^r + 3*ρ)
    (fun l => Balls.examineSlots B r G x y b A γ J endpoint probe (d l))
    (fun l q => ∀ e, d l = some e → q.Sound G x y b A γ H J ε (weight c) e)
    (fun l => W.examineSlots S h r hend hp hJ hT hr _)
  have hs := he.seq (f := Balls.pickSlots B r G x b A γ J d)
    (R := Divider p b A i j (fraction γ))
    (s := searches A (coreRadius b)*(10*r*T))
    (ε := searches A (coreRadius b)*(3/4:ℝ)^r) (by positivity) (by
      intro v hv
      apply (h.pickSlots r x b A γ hJ hT d v).weaken _ le_rfl le_rfl
      rintro Z rfl
      exact W.pick S hu tol hc hcov hv)
  exact hs.weaken (fun _ q => q) (by unfold surveyCalls; linarith)
    (by unfold surveyCalls; linarith)

end PathPrinting.Balls
