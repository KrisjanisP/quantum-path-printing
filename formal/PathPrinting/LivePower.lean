module

public import PathPrinting.LiveLaw
public import PathPrinting.PowerDeadline

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

open SimpleGraph Hash Terminal
variable {V : Type} [Fintype V] {G : SimpleGraph V} {s t : V} {K M : ℕ}

def onlineLaw (hr : G.Reachable s t) (a : ℕ) (c : V → ℕ)
    (f : V ↪ Bits (Direction.width (Fintype.card V)))
    (e : CutPacking (Fintype.card V)) (g : TagPacking (Fintype.card V)) : Paid (List V) :=
  let n := Fintype.card V
  Paid.seq (scaleCall G s t c n (2*n^2) (1/(n:ℝ)^(a+2))) fun T =>
    liveScale (Classical.choice hr) T (a+2) c f e g

theorem onlineLaw_good (hG : G.IsAcyclic) (hr : G.Reachable s t) (hne : s ≠ t)
    (c : V → ℕ) (hc : ∀ v, 1 ≤ c v) (hports : ∀ v, ports G v ≤ c v)
    (hw : ∑ v, c v ≤ 2*(Fintype.card V)^2)
    (a : ℕ) (ha : a+22 ≤ Nat.clog 2 (Fintype.card V))
    (f : V ↪ Bits (Direction.width (Fintype.card V)))
    (e : CutPacking (Fintype.card V)) (g : TagPacking (Fintype.card V))
    (p : G.Walk s t) (hp : p.IsPath) :
    let n := Fintype.card V
    Paid.Meets (onlineLaw hr a c f e g) (· = p.support)
      (powerRate n * Real.sqrt ((p.length:ℝ)*volume G s c)) (1/(n:ℝ)^a) := by
  simp only [onlineLaw,live_independent p (Classical.choice hr)]
  apply after_scale hG p hp hne c hc hports hw a ha
  exact fun T ht hl hu => liveScale_good hG p hp hne T (a+2) ht hl hu (by omega) c hc hports hw f e g

/-- Single-pair retry law. The exact walk field used to instantiate
`onlineLaw` has no effect, by `live_independent`. -/
def onlineProgram (hr : G.Reachable s t) (a : ℕ) (c : V → ℕ) (K M : ℕ) :
    Paid (Option (List V)) :=
  let n := Fintype.card V
  if h : 0 < Nat.clog 2 n then
    let b := tapeLayouts n h
    Paid.timeout (onlineLaw hr a c (vertexLabels V) b.1 b.2) (powerCutoff n K M)
  else Paid.ret none

theorem onlineProgram_cap (hr : G.Reachable s t) (a : ℕ) (c : V → ℕ) (K M : ℕ) :
    Paid.Bound (onlineProgram hr a c K M) (powerCutoff (Fintype.card V) K M) := by
  simp only [onlineProgram]
  split
  · exact Paid.timeout_cap _ _
  · exact Paid.ret_bound _ _

/-- A distance-sensitive joint event and a worst-case power cutoff.
Each attempt draws one pair of seeds, measures one root and retains
that pair through acceptance. No gate or workspace bound is implicit. -/
theorem online_power (hG : G.IsAcyclic) (hr : G.Reachable s t) (hne : s ≠ t)
    (c : V → ℕ) (hc : ∀ v, 1 ≤ c v) (hports : ∀ v, ports G v ≤ c v)
    (hw : ∑ v, c v ≤ 2*(Fintype.card V)^2)
    (a : ℕ) (ha : a+22 ≤ Nat.clog 2 (Fintype.card V))
    (hk : G.dist s t ≤ K) (hm : volume G s c ≤ M) :
    let n := Fintype.card V
    let law := onlineProgram hr a c K M
    Paid.Bound law (powerCutoff n K M) ∧
      Paid.Meets law (ShortestOutput G s t)
        (powerRate n * Real.sqrt ((G.dist s t:ℝ)*volume G s c)) (1/(n:ℝ)^a) := by
  intro n law
  refine ⟨onlineProgram_cap hr a c K M,?_⟩
  have hn : 0 < Nat.clog 2 (Fintype.card V) := by omega
  obtain ⟨p,hp⟩ := hr.exists_walk_length_eq_dist
  have hpath := p.isPath_of_length_eq_dist hp
  let b := tapeLayouts n hn
  have hg := onlineLaw_good hG hr hne c hc hports hw a ha (vertexLabels V) b.1 b.2 p hpath
  simp only [law,onlineProgram,dite_eq_left hn]
  exact cutoff_shortest p hpath hp hk hm hg

end PathPrinting.Forest
