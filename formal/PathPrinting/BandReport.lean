module

public import PathPrinting.BandFlow
public import PathPrinting.FirstReturn
public import PathPrinting.TallyCode

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph GraphFlow Flow Confidence

/-- A state can retain earlier measurements. The witness, flow and
positions never enter the test. A null sample has no coordinate. -/
structure BandTest (V S : Type) where
  read : S → V → PMF ℝ
  resume : S → Option (V × ℝ) → S

namespace BandTest

variable {V S : Type} {G : SimpleGraph V} {x y : V}
  (T : BandTest V S) (N : Net V G.edgeSet) (μ : PMF (Option G.edgeSet))

abbrev Report (G : SimpleGraph V) := Option (G.edgeSet × Bool × ℝ)

def report (s : S) : PMF (Report G) :=
  μ.bind fun
    | none => PMF.pure none
    | some e => (Forest.uniformSymbol Bool).bind fun b =>
        (T.read s (endpoint N e b)).map fun a => some (e,b,a)

def source : Report G → Option G.edgeSet := Option.map Prod.fst

theorem marginal (s : S) : (T.report N μ s).map source = μ := by
  rw [report,PMF.map_bind]
  conv => rhs; rw [← PMF.bind_pure μ]
  congr 1
  funext e
  cases e with
  | none => rw [← PMF.bind_pure_comp,PMF.pure_bind]; rfl
  | some e =>
    rw [PMF.map_bind]
    have h (b : Bool) : ((T.read s (endpoint N e b)).map fun a => some (e,b,a)).map
        source = PMF.pure (some e) := by
      rw [PMF.map_comp]
      exact PMF.map_const (T.read s (endpoint N e b)) (some e)
    simp only [h,PMF.bind_const]

def decideAt (lo w : ℝ) (s : S) : Report G → S ⊕ (G.edgeSet × Bool)
  | none => .inl (T.resume s none)
  | some (e,b,a) =>
    if lo ≤ a ∧ a ≤ lo+w then .inr (e,b)
    else .inl (T.resume s (some (endpoint N e b,a)))

def trial (lo w : ℝ) (s : S) := (T.report N μ s).map (T.decideAt N lo w s)

def select (lo w : ℝ) (m : ℕ) (s : S) := firstReturn (T.trial N μ lo w) m s

def Accurate (p : G.Walk x y) (g : ℕ → ℝ) (w : ℝ) : Report G → Prop
  | none => True
  | some (e,b,a) => ∀ k ≤ p.length, endpoint N e b = p.getVert k → |a-g k| ≤ w/8

/-- Only path vertices need a reliable coordinate. The miss budget
is valid at every state, including ones selected by earlier reports. -/
def Reliable (p : G.Walk x y) (g : ℕ → ℝ) (w η : ℝ) :=
  ∀ s k, k ≤ p.length → miss (T.read s (p.getVert k)) (fun a => |a-g k| ≤ w/8) ≤ η

variable {T N μ} {g : ℕ → ℝ} {w η : ℝ} {p : G.Walk x y}

theorem Reliable.report (h : T.Reliable p g w η) (hp : p.length = G.dist x y)
    (he : 0 ≤ η) (N : Net V G.edgeSet) (μ : PMF (Option G.edgeSet)) (s : S) :
    miss (T.report N μ s) (Accurate N p g w) ≤ η := by
  have zero {A : Type} (q : PMF A) : miss q (fun _ => True) ≤ 0 := by
    simp [miss]
  unfold BandTest.report
  rw [← zero_add η]
  apply miss_bind (zero μ) he
  rintro (_|e) _
  · exact (miss_pure (show Accurate N p g w none from trivial)).le.trans he
  rw [← zero_add η]
  apply miss_bind (zero (Forest.uniformSymbol Bool)) he
  intro b _
  simp only [miss,PMF.toOuterMeasure_map_apply]
  by_cases hv : ∃ k ≤ p.length, endpoint N e b = p.getVert k
  · obtain ⟨k,hk,hv⟩ := hv
    have ht := h s k hk
    rw [← hv] at ht
    refine le_trans (miss_mono (ok := fun a => |a-g k| ≤ w/8)
      (good := fun a => Accurate N p g w (some (e,b,a))) ?_) ht
    intro a ha l hl heq
    have hkl := prefix_dist p hp hk
    rw [← hv, heq, prefix_dist p hp hl] at hkl
    rwa [hkl]
  · have hh (a : ℝ) : Accurate N p g w (some (e,b,a)) := by
      intro k hk heq
      exact (hv ⟨k,hk,heq⟩).elim
    refine le_trans (miss_mono (ok := fun _ => True)
      (good := fun a => Accurate N p g w (some (e,b,a))) (fun a _ => hh a)) ?_
    exact (zero _).trans he

end BandTest
end PathPrinting.Electrical
