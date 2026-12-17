module

public import PathPrinting.ArborScale
public import PathPrinting.RankReturn

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor
open SimpleGraph Terminal

variable {V : Type} [Fintype V] {a K M : ℕ} {G : SimpleGraph V} {s t : V}

def run (b : Setup V) (a : ℕ) (G : SimpleGraph V) (c : V → ℕ) : Scribe V (StreamState V a) :=
  fun x => (program b a x).serve (respond b G c)

def law (b : Setup V) (a : ℕ) (G : SimpleGraph V) (c : V → ℕ) (K M : ℕ) :=
  (run b a G c).limited (streamFuel (Fintype.card V)) none (powerCutoff (Fintype.card V) K M)

def publicSetup (s t : V) (hu : 0 < Nat.clog 2 (Fintype.card V))
    (decode : Option ℕ → Option V) (h : ∀ r, decode r = unrank (vertexLabels V) r) :
    Setup V :=
  let e := tapeLayouts (Fintype.card V) hu
  ⟨s,t,vertexLabels V,e.1,e.2,decode,h⟩

variable (hu : 0 < Nat.clog 2 (Fintype.card V)) (decode : Option ℕ → Option V)
  (h : ∀ r, decode r = unrank (vertexLabels V) r)

/-- Extensional equality on all states, including corrupt cells and
interrupted rehearsals. The program and its reply types precede `G`. -/
theorem run_eq (hr : G.Reachable s t) (a : ℕ) (c : V → ℕ) :
    run (publicSetup s t hu decode h) a G c = streamStep hr a c := by
  funext x
  rw [streamStep,dite_eq_left hu]
  exact program_eq (publicSetup s t hu decode h) a (G := G) c (Classical.choice hr) x

theorem law_eq (hr : G.Reachable s t) (a : ℕ) (c : V → ℕ) (K M : ℕ) :
    law (publicSetup s t hu decode h) a G c K M = streamProgram hr a c K M := by
  rw [law,run_eq hu decode h hr]
  rfl

/-- `M` limits the billed powers. The component clocks themselves
still use the public total capacity. -/
theorem power (hG : G.IsAcyclic) (hr : G.Reachable s t) (hne : s ≠ t)
    (c : V → ℕ) (hc : ∀ v, 1 ≤ c v) (hp : ∀ v, ports G v ≤ c v)
    (hw : ∑ v, c v ≤ 2*(Fintype.card V)^2)
    (ha : a+22 ≤ Nat.clog 2 (Fintype.card V))
    (hk : G.dist s t ≤ K) (hk' : K ≤ Fintype.card V)
    (hm : volume G s c ≤ M) (hm' : M ≤ 2*(Fintype.card V)^2) :
    let n := Fintype.card V
    let P := law (publicSetup s t hu decode h) a G c K M
    Nonempty (Registers V a K M ↪ (Fin (streamWidth a * Nat.clog 2 n) → Bool)) ∧
      Paid.Bound P (powerCutoff n K M) ∧
      Paid.Meets P (Printed G s t)
        (powerRate n * Real.sqrt ((G.dist s t:ℝ)*volume G s c)) (1/(n:ℝ)^a) := by
  rw [law_eq hu decode h hr]
  exact stream_power hG hr hne c hc hp hw a ha hk hk' hm hm'

variable {n : ℕ}

def numbered (s t : Fin n) (hu : 0 < Nat.clog 2 (Fintype.card (Fin n))) : Setup (Fin n) :=
  publicSetup s t hu (decodeRank n) (decodeRank_eq n)

end PathPrinting.Forest.Arbor
