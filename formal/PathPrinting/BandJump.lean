module

public import PathPrinting.BandTrials
public import PathPrinting.BandPair
public import PathPrinting.BandNarrow

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph Flow Confidence

variable {V S : Type} {G : SimpleGraph V} {x y : V}

def Ordered (p : G.Walk x y) (a b : V) :=
  a ≠ b ∧ ∃ i j, i < j ∧ j ≤ p.length ∧ p.getVert i = a ∧ p.getVert j = b

namespace BandTest

variable (T : BandTest V S) (N : Net V G.edgeSet) (μ : PMF (Option G.edgeSet))
  (z w : ℝ) (m : ℕ) (s : S) (next : V → S)

def vertex (N : Net V G.edgeSet) (u : G.edgeSet × Bool) := endpoint N u.1 u.2

def finish (N : Net V G.edgeSet) (uv : (G.edgeSet × Bool) × (G.edgeSet × Bool)) :
    Option (V × V) := by
  classical
  exact if vertex N uv.1 = vertex N uv.2 then none else some (vertex N uv.1,vertex N uv.2)

/-- The first vertex can determine the initial state of the second
search. The two samples never share a random draw. -/
def jump : PMF (Option (V × V)) :=
  (pairTry (T.select N μ (z-2*w) w m s)
    (fun u => T.select N μ (z+w) w m (next (vertex N u)))).map
      (fun z => z.bind (finish N))

theorem jump_lower (U W : Set (G.edgeSet × Bool)) (R : V → V → Prop) {a : ℝ}
    (hne : ∀ u v, R u v → u ≠ v)
    (ha : 0 ≤ a)
    (hp : a ≤ chance (T.select N μ (z-2*w) w m s) (some '' U))
    (hq : ∀ t, a ≤ chance (T.select N μ (z+w) w m t) (some '' W))
    (h : ∀ u ∈ U, ∀ v ∈ W, R (vertex N u) (vertex N v)) :
    a^2 ≤ chance (T.jump N μ z w m s next) (some '' {t | R t.1 t.2}) := by
  have hl := pairTry_lower (T.select N μ (z-2*w) w m s)
    (fun u => T.select N μ (z+w) w m (next (vertex N u))) U W
    (fun u v => R (vertex N u) (vertex N v)) ha hp (fun _ _ => hq _) h
  rw [sq]
  apply hl.trans
  simp only [jump,chance,PMF.toOuterMeasure_map_apply]
  apply chance_mono
  rintro _ ⟨uv,huv,rfl⟩
  refine ⟨(vertex N uv.1, vertex N uv.2),huv,?_⟩
  simp [finish,hne _ _ huv]

theorem jump_miss (U W : Set (G.edgeSet × Bool)) (R : V → V → Prop) {a : ℝ}
    (hne : ∀ u v, R u v → u ≠ v)
    (hp : miss (T.select N μ (z-2*w) w m s) (fun u => u ∈ some '' U) ≤ a)
    (hq : ∀ t, miss (T.select N μ (z+w) w m t) (fun u => u ∈ some '' W) ≤ a)
    (h : ∀ u ∈ U, ∀ v ∈ W, R (vertex N u) (vertex N v)) :
    miss (T.jump N μ z w m s next) (fun u => u ∈ some '' {t | R t.1 t.2}) ≤ 2*a := by
  have ha := le_trans (miss_nonneg _ _) hp
  have hl := pairTry_miss (T.select N μ (z-2*w) w m s)
    (fun u => T.select N μ (z+w) w m (next (vertex N u))) U W
    (fun u v => R (vertex N u) (vertex N v)) ha hp (fun _ _ => hq _) h
  rw [two_mul,jump,miss,PMF.toOuterMeasure_map_apply]
  apply le_trans _ hl
  apply chance_mono
  intro u hu
  rintro ⟨uv,huv,rfl⟩
  apply hu
  exact ⟨(vertex N uv.1, vertex N uv.2),huv,by simp [finish,hne _ _ huv]⟩

end BandTest

theorem ordered_of_lt {p : G.Walk x y} (hp : p.length = G.dist x y)
    {i j : ℕ} (hij : i < j) (hj : j ≤ p.length) :
    Ordered p (p.getVert i) (p.getVert j) := by
  refine ⟨?_,i,j,hij,hj,rfl,rfl⟩
  intro h
  have hi := GraphFlow.prefix_dist p hp (hij.le.trans hj)
  rw [h,GraphFlow.prefix_dist p hp hj] at hi
  omega

end PathPrinting.Electrical
