module

public import PathPrinting.RootTest
public import PathPrinting.BatchEvent
public import PathPrinting.BranchRisk

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Terminal

open SimpleGraph Schedule MeasureTheory
variable {V : Type} [Fintype V] {G : SimpleGraph V} {s t : V} {K M : ℕ}

/-- First draw the scale measurements. The next experiment uses new
randomness with the law indexed by that scale. The property `Scaled`
is part of the success event, not an observable test of the distance. -/
def startRisk (G : SimpleGraph V) (s t : V) (c : V → ℕ) (d K M : ℕ)
    (δ : ℝ) (r : ℕ → ℝ) : ℝ :=
  let J := clockCap K M
  let n := trials (Scales K) J δ
  Confidence.after (law (fun _ : Scales K => G) s t c dyadic J)
    (fun ω => Scaled K d (volume G s c) n (reports n ω))
    (fun ω => crossing (fun i => reading (reports n ω i)))
    (fun i : Scales K => r (2*dyadic i))

theorem startRisk_le (hG : G.IsAcyclic) (p : G.Walk s t) (hp : p.IsPath) (hne : s ≠ t)
    (c : V → ℕ) (hc : ∀ v, 1 ≤ c v) (hports : ∀ v, ports G v ≤ c v)
    (hk : p.length ≤ K) (hw : volume G s c ≤ M) (δ : ℝ) (hδ : 0 < δ)
    (r : ℕ → ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (h : ∀ T, 0 < T → p.length ≤ T → T ≤ 8*p.length → T ≤ 8*K → r T ≤ ε) :
    startRisk G s t c p.length K M δ r ≤ δ + ε := by
  let J := clockCap K M
  let n := trials (Scales K) J δ
  apply Confidence.after_le _ _ _ _ _ _ (first_scale hG p hp hne c hc hports hk hw δ hδ)
    _ hε
  · intro ω hg
    obtain ⟨_,_,_,hl,hu,hk',_⟩ := hg
    exact h _ (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) hl hu hk'
  · intro i
    exact Confidence.estimate_event (I := Scales K × Index J) n
      (fun e => Scaled K p.length (volume G s c) n (fun a j => e (a,j)) ∧
        crossing (fun a => reading (fun j => e (a,j))) = i)

end PathPrinting.Forest.Terminal
