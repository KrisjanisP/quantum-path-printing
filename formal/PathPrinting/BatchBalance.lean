module

public import PathPrinting.AllOptima
public import PathPrinting.Witness
public import PathPrinting.Shells
public import PathPrinting.Substitution

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph GraphFlow
open scoped GraphFlow

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {x y : V}

private theorem subwalk_bounds (q : G.Walk x y)
    (hq : q.length = G.dist x y) {γ : ℝ} (hres : Locality.Resists q γ)
    {u v : V} (w : G.Walk u v)
    (hs : w.IsSubwalk q) (hpos : 0 < w.length) {r : ℝ}
    (hr : IsResistance G u v r) :
    γ * w.length ≤ r ∧ r ≤ w.length := by
  obtain ⟨z, hz, hl⟩ := hres w hs hpos
  have heq : z = r := le_antisymm (hr.2.2 _ hz.2.1) (hz.2.2 _ hr.2.1)
  subst z
  obtain ⟨N, hN⟩ := exists_orientation G
  have hp := Walk.isPath_of_isSubwalk hs (q.isPath_of_length_eq_dist hq)
  have huv : u ≠ v := by
    intro h
    subst v
    exact hpos.ne' (Walk.isPath_iff_nil.mp hp).length_eq_zero
  obtain ⟨F, hF, hFle⟩ := exists_electric_le_path G N hN w hp
  have he := electric_resistance N hN huv hF
  exact ⟨hl, (he.2.2 _ hr.2.1).trans hFle⟩

/-- The estimated resistance ratio accepts central edges and every accepted
edge is balanced on both sides. -/
theorem balance (q : G.Walk x y) (hq : q.length = G.dist x y)
    (k : ℕ) (hk : k < q.length)
    {γ c ρ H l r a : ℝ} (hγ : 0 < γ) (hres : Locality.Resists q γ)
    (hc : 0 < c) (hρ : ρ = c * γ^2 / 64)
    (hH : (q.length : ℝ) ≤ H) (hHupper : H ≤ 16 * q.length / γ)
    (hl : IsResistance G x (q.getVert (k+1)) l)
    (hr : IsResistance G (q.getVert k) y r)
    (ha : |a - min l r / H| ≤ ρ) :
    ((c * q.length ≤ (k+1 : ℕ) ∧ c * q.length ≤ (q.length-k : ℕ)) →
      4*ρ ≤ min l r / H ∧ 2*ρ ≤ a) ∧
    (2*ρ ≤ a → ρ*H ≤ (k+1 : ℕ) ∧ ρ*H ≤ (q.length-k : ℕ) ∧
      ρ*q.length ≤ ρ*H) := by
  have ht : (q.take (k+1)).length = k+1 := by simp [Nat.min_eq_left (by omega : k+1 ≤ q.length)]
  have hd : (q.drop k).length = q.length-k := by simp
  have hb₁ := subwalk_bounds q hq hres (q.take (k+1))
    (q.isSubwalk_take (k+1)) (by rw [ht]; omega) hl
  have hb₂ := subwalk_bounds q hq hres (q.drop k)
    (q.isSubwalk_drop k) (by rw [hd]; omega) hr
  rw [ht] at hb₁
  rw [hd] at hb₂
  have hlen : (0 : ℝ) < q.length := by exact_mod_cast (show 0 < q.length by omega)
  have hHp : 0 < H := lt_of_lt_of_le hlen hH
  have hρp : 0 < ρ := by rw [hρ]; positivity
  have herr := abs_le.mp ha
  have hscale : 4 * ρ * H ≤ γ * (c * q.length) := by
    have hmul := mul_le_mul_of_nonneg_left hHupper (show 0 ≤ 4 * ρ by positivity)
    rw [hρ] at hmul ⊢
    have hg : γ ≠ 0 := ne_of_gt hγ
    field_simp at hmul
    nlinarith [sq_nonneg γ]
  constructor
  · intro hm
    have hleft := mul_le_mul_of_nonneg_left hm.1 hγ.le
    have hright := mul_le_mul_of_nonneg_left hm.2 hγ.le
    have hmin : 4 * ρ * H ≤ min l r := le_min (by linarith) (by linarith)
    have ht' : 4 * ρ ≤ min l r / H := (le_div_iff₀ hHp).2 hmin
    exact ⟨ht', by linarith⟩
  · intro ha'
    have hmin : ρ ≤ min l r / H := by linarith
    have hmin' : ρ * H ≤ min l r := (le_div_iff₀ hHp).1 hmin
    refine ⟨?_, ?_, mul_le_mul_of_nonneg_left hH hρp.le⟩
    · exact (hmin'.trans (min_le_left _ _)).trans hb₁.2
    · exact (hmin'.trans (min_le_right _ _)).trans hb₂.2

/-- A shortest replacement in a subgraph inherits the ambient resistance
lower bounds, independently of the density parameter of the witness. -/
theorem true_resists {D G : SimpleGraph V} (hDG : D ≤ G) {s t x y : V}
    (P : G.Walk s t) (hP : P.IsPath) {β μ γ : ℝ}
    (hb : 0 < β) (hp : DeletionCount P β) (hg : 0 < γ)
    (hgb : γ ≤ β / (32 + 33 * β))
    (o : G.Walk s t) (ho : o.length = G.dist s t)
    (w q : D.Walk x y) (hw : Witness w μ)
    (hwo : (w.mapLe hDG).IsSubwalk o) (hq : q.length = D.dist x y) :
    Locality.Resists q γ := by
  obtain ⟨l, r, _, hopt, _⟩ :=
    substitute_optimum hDG o ho w q hwo (hq.trans hw.1.symm)
  intro a b u hu hpos
  have hmap : (u.mapLe hDG).IsSubwalk (q.mapLe hDG) := by
    obtain ⟨l', r', he⟩ := hu
    refine ⟨l'.mapLe hDG, r'.mapLe hDG, ?_⟩
    have hh := congrArg (fun z => z.mapLe hDG) he
    simpa using hh
  have hwhole : (q.mapLe hDG).IsSubwalk ((l.append (q.mapLe hDG)).append r) :=
    ⟨l, r, rfl⟩
  obtain ⟨R, hR, hbound⟩ := all_optima P hP hb hp hg hgb _ hopt
    (u.mapLe hDG) (hmap.trans hwhole) (by simpa using hpos)
  have hRD : ResistanceGE D a b R := by
    obtain ⟨v, hv, he⟩ := hR.2.1
    refine ⟨v, hv, ?_⟩
    have hm := ClockReuse.energy_mono D G v hDG
    have hm' := mul_le_mul_of_nonneg_left hm hR.1.le
    linarith
  have hup := Walk.isPath_of_isSubwalk hu (q.isPath_of_length_eq_dist hq)
  have hab : a ≠ b := by
    intro h
    subst b
    exact hpos.ne' (Walk.isPath_iff_nil.mp hup).length_eq_zero
  obtain ⟨N, hN⟩ := exists_orientation D
  obtain ⟨F, hF, _⟩ := exists_electric_le_path D N hN u hup
  have he := electric_resistance N hN hab hF
  refine ⟨_, he, ?_⟩
  have hle := he.2.2 _ hRD
  simpa only [Walk.length_mapLe] using hbound.trans hle

end PathPrinting.Electrical
