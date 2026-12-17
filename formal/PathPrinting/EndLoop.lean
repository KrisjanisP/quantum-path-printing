module

public import PathPrinting.EndWrong

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph GraphFlow Confidence

variable {V : Type} [Fintype V] {G : SimpleGraph V} {x y u v : V}
  {p : G.Walk x y} {e : G.edgeSet} {R B γ κ L ε η ξ δ d : ℝ}

/-- One fixed-guard run. The guard and the laws on true pairs must
meet the explicit calibration, steering and error budgets. Other
histories may use arbitrary laws. Only rejection is claimed here. -/
theorem loop_rejection (S : Type) (hp : p.length = G.dist x y) (hpos : 0 < p.length)
    (hR : IsResistance G x y R) (hB : (p.length:ℝ)-R ≤ B)
    (hg : 0 < γ) (hk : 0 < κ) (hb : 0 ≤ B) (he : 0 ≤ ε+η) (hx : 0 ≤ ξ)
    (hL : 1 ≤ L) (n : ℕ) (hn : p.length ≤ n)
    (go : V × V → Bool) (step : V × V → PMF (Option (V × V)))
    (active : ∀ s, truePair p s → go s = true → L ≤ spanSize G s)
    (run : ∀ s, truePair p s → go s = true → step s = PMF.pure none ∨
      ∃ (q : G.Walk s.1 s.2), q.IsSubwalk p ∧
        ∃ D : Round q S γ B κ ε η ξ, step s = D.law)
    (hprice : chargeSlope B γ κ*(16/(15*L)) +
      Nat.clog 2 (n+1)*chargeBase γ κ (ε+η) ξ ≤ 1/4)
    (hedge : e.val = s(u,v)) (adj : G.Adj u v) (hw : ¬ adj.toWalk.IsSubwalk p)
    (last : V × V → PMF (Option (V × V)))
    (ht : ∀ a, truePair p a → go a = false → LastStep p S γ d a (last a))
    (hd : 0 ≤ d) (hc : (passageRate γ d)^2 ≤ 1)
    (read : V × V → PMF (ℝ × ℝ)) (hr : EndSound p e u read δ)
    (hδ : 0 ≤ δ) (hu : δ ≤ 1/3) :
    rejectRate γ d ≤ chance
      (oneRun u (retryJump go step (Nat.clog 2 (n+1)) (x,y)) last read) {false} :=
  reject_wrong S (p.isPath_of_length_eq_dist hp) hedge adj hw
    ((loop_run S hp hpos hR hB hg hk hb he hx hL n hn go step active run).trans hprice)
    ht hd hc hr hδ hu

end PathPrinting.Electrical
