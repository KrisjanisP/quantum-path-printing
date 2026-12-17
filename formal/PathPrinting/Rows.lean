module

public import PathPrinting.Search
public import PathPrinting.Fixed
public import PathPrinting.Draw

@[expose] public section
noncomputable section

namespace PathPrinting.Forest.Search

open SimpleGraph Slots Schedule MeasureTheory
open scoped PathPrinting.GraphFlow

variable {V : Type} [Fintype V] {G : SimpleGraph V} (Q : Search G)

def pmf (r : Q.Row) : PMF (Option G.edgeSet) := by
  classical
  exact match r with
    | (i,j,x,y) =>
      Events.draw (edgeTag Bool G.edgeSet _)
        (minus (Q.two x y (2^j.val)) ((2:ℝ)^j.val) i)
        (minus_norm (Q.two x y (2^j.val)) ((2:ℝ)^j.val) i)

def Relevant (i : Q.Clock) (j : Q.Scale) {x y : V} (p : G.Walk x y) : Prop :=
  G.Reachable Q.root x ∧ p.IsPath ∧ 0 < p.length ∧
    (Q.H:ℝ)*Q.volume ≤ (tick i:ℝ)^2 ∧
    (p.length:ℝ)/2 ≤ (2:ℝ)^j.val ∧ (2:ℝ)^j.val ≤ 4*p.length

def desired : Q.Row → Set (Option G.edgeSet)
  | (i,j,x,y) => {d | ∀ p : G.Walk x y, Q.Relevant i j p → d ∈ middleEvent p}

theorem row_mass [MeasurableSpace (Option G.edgeSet)]
    [MeasurableSingletonClass (Option G.edgeSet)] (hQ : Q.Valid) (r : Q.Row) :
    7/100 ≤ (Q.pmf r).toMeasure.real (Q.desired r) := by
  classical
  rcases r with ⟨i,j,x,y⟩
  by_cases hex : ∃ p : G.Walk x y, Q.Relevant i j p
  · obtain ⟨p, hr⟩ := hex
    have hdes : Q.desired (i,j,x,y) = middleEvent p := by
      ext d
      constructor
      · intro hd
        exact hd p hr
      · intro hd q hq
        have heq : q = p :=
          Subtype.mk.inj (hQ.acyclic.subsingleton_path x y |>.elim ⟨q, hq.2.1⟩ ⟨p, hr.2.1⟩)
        simpa [heq] using hd
    have hpdist := forest_dist hQ.acyclic p hr.2.1
    have hne : x ≠ y := by
      have hpos := hr.2.2.1
      intro he
      subst y
      have h := (SimpleGraph.Walk.isPath_iff_nil.mp hr.2.1).length_eq_zero
      omega
    let L := Q.two x y (2^j.val)
    have hv : L.Valid Q.weight ((2:ℝ)^j.val) := by
      have hn : 1 ≤ (2:ℕ)^j.val := Nat.one_le_iff_ne_zero.mpr (by positivity)
      simpa [L] using Q.two_valid hQ x y (2^j.val) hne hn
    have hh : 0 < (2:ℝ)^j.val := by positivity
    have hhH : (2:ℝ)^j.val ≤ 16*(Q.H:ℝ) := by
      have h := (Q.size_bounds j false).2
      dsimp [size] at h
      exact_mod_cast h
    have hx : G.Reachable Q.root (L.pin true) := by
      simpa [L, two, PathPrinting.Layout.layout] using hr.1
    have hy : G.Reachable Q.root (L.pin false) := by
      have h := hr.1.trans p.reachable
      simpa [L, two, PathPrinting.Layout.layout] using h
    have hor : GraphFlow.IsOrientation G L.G := by
      simpa [L, two, PathPrinting.Layout.layout] using net_ok G
    have hpplus := fixed_plus L Q.weight Q.root Q.H ((2:ℝ)^j.val) i hh hhH
      Q.weight_nonneg hv hor hx hy hr.2.2.2.1
    have hs := sample_balanced L hQ.acyclic hor p hpdist hr.2.2.1 ((2:ℝ)^j.val)
      hr.2.2.2.2.1 hr.2.2.2.2.2
      (longClock i) 17 (longClock_ge i) Q.weight hv Q.weight_nonneg hpplus.2
    rw [hdes]
    rw [show Q.pmf (i,j,x,y) =
      Events.draw (edgeTag Bool G.edgeSet _) (minus L ((2:ℝ)^j.val) i)
        (minus_norm L ((2:ℝ)^j.val) i) by rfl]
    rw [Events.draw_real]
    simpa [minus, middleEvent, L, two, PathPrinting.Layout.layout] using hs
  · have hdes : Q.desired (i,j,x,y) = Set.univ := by
      ext d
      simp only [desired, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro p hp
      exact (hex ⟨p, hp⟩).elim
    rw [hdes]
    simp
    norm_num

end PathPrinting.Forest.Search
