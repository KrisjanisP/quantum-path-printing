module

public import PathPrinting.LightBudget

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph GraphFlow Locality

variable {V : Type} [Fintype V] {D G : SimpleGraph V} {s t x y : V}
  {o : G.Walk s t} {w : D.Walk x y} {U : ℝ}

omit [Fintype V] in
theorem true_span (hDG : D ≤ G) (hw : (w.mapLe hDG).IsSubwalk o)
    (hl : 0 < w.length) (hU : 1 ≤ U) :
    ∃ I : Span o.length, I.len = w.length ∧ o.getVert I.left = x ∧ o.getVert I.right = y ∧
      ClockReuse.Ball G (o.getVert I.left) x (U * I.len) ∧
      ClockReuse.Ball G (o.getVert I.left) y (U * I.len) := by
  obtain ⟨i, j, hij, hj, hi, hj', hlen⟩ := subwalk_indices o (w.mapLe hDG) hw
  have hlen' : w.length = j - i := by simpa using hlen
  have hlt : i < j := by omega
  let I : Span o.length := ⟨i, j, hlt, hj⟩
  have hI : I.len = w.length := hlen'.symm
  refine ⟨I, hI, hi, hj', ?_, ?_⟩
  · apply Balls.clockBall_iff.mpr
    rw [show o.getVert I.left = x from hi]
    refine ⟨.rfl, ?_⟩
    simp only [SimpleGraph.dist_self, Nat.cast_zero]
    positivity
  · apply Balls.clockBall_iff.mpr
    rw [show o.getVert I.left = x from hi]
    refine ⟨(w.mapLe hDG).reachable, ?_⟩
    have hd : (G.dist x y : ℝ) ≤ w.length := by
      exact_mod_cast (show G.dist x y ≤ w.length by simpa using SimpleGraph.dist_le (w.mapLe hDG))
    rw [hI]
    nlinarith [Nat.cast_nonneg (α := ℝ) w.length]

theorem true_signal (hDG : D ≤ G) (P : G.Walk s t) (hP : P.IsPath)
    {β γ : ℝ} (hb : 0 < β) (hp : DeletionCount P β) (hg : 0 < γ)
    (hgb : γ ≤ β / (32 + 33 * β)) (ho : o.length = G.dist s t)
    (hw : (w.mapLe hDG).IsSubwalk o) (hl : 0 < w.length) :
    ∃ r, IsResistance G x y r ∧ γ * w.length ≤ r ∧ r ≤ w.length := by
  have hpos : 0 < (w.mapLe hDG).length := by simpa using hl
  obtain ⟨r, hr, hlow⟩ := all_optima P hP hb hp hg hgb o ho (w.mapLe hDG) hw hpos
  have hpath := Walk.isPath_of_isSubwalk hw (o.isPath_of_length_eq_dist ho)
  have hxy : x ≠ y := by
    intro he
    subst y
    exact hpos.ne' (Walk.isPath_iff_nil.mp hpath).length_eq_zero
  obtain ⟨N, hN⟩ := exists_orientation G
  obtain ⟨F, hF, hbound⟩ := exists_electric_le_path G N hN (w.mapLe hDG) hpath
  have he := electric_resistance N hN hxy hF
  refine ⟨r, hr, ?_, ?_⟩
  · simpa using hlow
  · have hle := he.2.2 r hr.2.1
    exact hle.trans (by simpa using hbound)

end PathPrinting.Electrical
