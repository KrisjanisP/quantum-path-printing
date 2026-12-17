module

public import PathPrinting.EndBypass
public import PathPrinting.EndChance

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph GraphFlow Flow Confidence

variable {V : Type} [Fintype V] {G : SimpleGraph V} {x y u v : V}
  {p : G.Walk x y} {e : G.edgeSet} {δ : ℝ}

/-- Failure of either search rejects the candidate. A pair of
measurements is just a reply law: the second component can be padded
if the shorter test was never reached. -/
def decidePair (u : V) (read : V × V → PMF (ℝ × ℝ)) :
    Option (V × V) → PMF Bool
  | none => PMF.pure false
  | some a => by
    classical
    exact (read a).map fun z => decide (passes a.1 u z.1 z.2)

def EndSound (p : G.Walk x y) (e : G.edgeSet) (u : V)
    (read : V × V → PMF (ℝ × ℝ)) (δ : ℝ) : Prop :=
  ∀ (a : V × V) (q : G.Walk a.1 a.2), q.IsSubwalk p → 0 < q.length →
    miss (read a) (fun z => ∃ H ε, FinalRead q e u H ε z.1 z.2) ≤ δ

omit [Fintype V] in
theorem chance_good {A : Type} {p : PMF A} {P : A → Prop} (h : miss p P ≤ δ) :
    1-δ ≤ chance p {a | P a} := by
  change chance p {a | P a}ᶜ ≤ δ at h
  rw [chance_compl] at h
  linarith

theorem EndSound.reject {read : V × V → PMF (ℝ × ℝ)}
    (h : EndSound p e u read δ) (hp : p.IsPath) (he : e.val = s(u,v))
    (adj : G.Adj u v) (hw : ¬ adj.toWalk.IsSubwalk p)
    (hd : 0 ≤ δ) (a : Option (V × V)) (ha : a ∈ stillTrue p) :
    1-δ ≤ chance (decidePair u read a) {false} := by
  classical
  cases a with
  | none =>
    rw [decidePair,chance,PMF.toOuterMeasure_pure_apply]
    simp [hd]
  | some a =>
    obtain ⟨q,hq,hl⟩ := ha a rfl
    obtain ⟨N,ho⟩ := exists_orientation G
    apply (chance_good (h a q hq hl)).trans
    simp only [decidePair,chance,PMF.toOuterMeasure_map_apply]
    apply chance_mono
    rintro z ⟨H,ε,hz⟩
    have hn : ¬ passes a.1 u z.1 z.2 := fun hs =>
      hw ((hz.forward ho (Walk.isPath_of_isSubwalk hq hp) he adj hs).trans hq)
    simp [hn]

end PathPrinting.Electrical
