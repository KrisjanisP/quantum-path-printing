module

public import PathPrinting.Concavity
public import PathPrinting.WireCut
public import PathPrinting.Propagation

@[expose] public section
noncomputable section
namespace PathPrinting.GraphFlow
open SimpleGraph Flow

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {x y : V}

lemma gamma_factor {β γ : ℝ} (hβ : 0 < β) (hγβ : γ ≤ β/(32+33*β)) :
    γ * lengthFactor β ≤ 1 := by
  have h := (le_div_iff₀ (by positivity : 0 < 32+33*β)).mp hγβ
  unfold lengthFactor
  field_simp
  linarith

/-- Local concavity at a new vertex, for every other point on the
second optimum. No series-parallel substitution is necessary. -/
theorem wire_concavity (N : Net V G.edgeSet) (hN : IsOrientation G N)
    (p q : G.Walk x y) (hp : p.length = G.dist x y) (hq : q.length = G.dist x y)
    {β : ℝ} (hβ : 0 < β) (H : DeletionCount p β)
    (i j : ℕ) (hi : 0 < i) (hi' : i < q.length) (hj : j ≤ q.length)
    (hne : p.getVert i ≠ q.getVert i) (hij : i ≠ j) :
    res N (q.getVert (i-1)) (q.getVert j) + res N (q.getVert (i+1)) (q.getVert j) ≤
      2 * res N (q.getVert i) (q.getVert j) := by
  obtain ⟨f,hfi,hf,hflat⟩ := wire_cut p q hp hq hβ H hi' hne
  have hi₀ : i-1+1 = i := by omega
  have ha := q.adj_getVert_succ (by omega : i-1 < q.length)
  rw [hi₀] at ha
  have hb := q.adj_getVert_succ hi'
  have hneigh : q.getVert (i-1) ≠ q.getVert (i+1) := by
    intro he
    have h := prefix_dist q hq (by omega : i-1 ≤ q.length)
    rw [he, prefix_dist q hq (i := i+1) hi'] at h
    omega
  have hr := (q.take i).reachable.symm.trans (q.take j).reachable
  apply res_concave N hN ha.symm hb hneigh hr f hfi (hf _ (by omega) (by omega))
    (hf _ (by omega) (by omega)) (hf j hj hij.symm)
  intro u v huv hl hr'
  apply hflat huv _ hr'
  rw [stepEdge, hi₀, Sym2.eq_swap (a := q.getVert (i-1))]
  exact hl

/-- Apply the one-dimensional maximum principle in each coordinate of
the second optimum. Common vertices give boundary data on the old path;
the diagonal supplies the other boundary. -/
theorem all_optima_indexed (N : Net V G.edgeSet) (hN : IsOrientation G N)
    (p q : G.Walk x y) (hp : p.IsPath) {β γ : ℝ} (hβ : 0 < β)
    (H : DeletionCount p β) (hq : q.length = G.dist x y)
    (hγ : 0 < γ) (hγβ : γ ≤ β/(32+33*β)) :
    ∀ i j : ℕ, i ≤ j → j ≤ q.length →
      γ*((j:ℝ)-(i:ℝ)) ≤ res N (q.getVert i) (q.getVert j) := by
  have H' := (deletionCount_iff N hN p hp β).mp H
  have hp' := length_eq_dist_of_hereditaryMarkedCount G N hN p hp hβ H'
  have hlen := hp'.trans hq.symm
  refine propagate_pair q.length (fun i => p.getVert i = q.getVert i)
    (fun i j => res N (q.getVert i) (q.getVert j)) γ (by simp) ?_
    (fun _ _ => res_symm N _ _) (fun _ => res_self N _) ?_
    (wire_concavity N hN p q hp' hq hβ H)
  · exact (p.getVert_of_length_le hlen.le).trans q.getVert_length.symm
  · intro i j hij hj hi' hj'
    obtain ⟨w, hw, hwl⟩ := segment_exists p hij (hj.trans hlen.ge)
    obtain ⟨F, hf, _⟩ := exists_electric_le_path G N hN w (Walk.isPath_of_isSubwalk hw hp)
    have h := hereditary_length_bound N hN p hp hβ H' w hw F hf
    rw [hwl, Nat.cast_sub hij] at h
    rw [← hi', ← hj', res_eq N hf]
    calc
      _ ≤ γ * (lengthFactor β * energy F) := mul_le_mul_of_nonneg_left h hγ.le
      _ ≤ energy F := by
        rw [← mul_assoc]
        exact mul_le_of_le_one_left (energy_nonneg F) (gamma_factor hβ hγβ)

/-- Equation `eq:all-optima` for any shortest walk, including detours
that have no marked edges of their own. -/
theorem all_optima (p : G.Walk x y) (hp : p.IsPath) {β γ : ℝ} (hβ : 0 < β)
    (H : DeletionCount p β) (hγ : 0 < γ) (hγβ : γ ≤ β/(32+33*β))
    (q : G.Walk x y) (hq : q.length = G.dist x y)
    {a b : V} (w : G.Walk a b) (hw : w.IsSubwalk q) (hpos : 0 < w.length) :
    ∃ r, IsResistance G a b r ∧ γ * w.length ≤ r := by
  obtain ⟨N,hN⟩ := exists_orientation G
  have hw' := Walk.isPath_of_isSubwalk hw (q.isPath_of_length_eq_dist hq)
  have hab : a ≠ b := by
    intro he
    subst b
    exact hpos.ne' (Walk.isPath_iff_nil.mp hw').length_eq_zero
  obtain ⟨i,j,hij,hj,hi',hj',hlen⟩ := subwalk_indices q w hw
  have hl := all_optima_indexed N hN p q hp hβ H hq hγ hγβ i j hij hj
  obtain ⟨F,hF,_⟩ := exists_electric_le_path G N hN w hw'
  refine ⟨energy F, electric_resistance N hN hab hF, ?_⟩
  rw [hi', hj', res_eq N hF] at hl
  rwa [hlen, Nat.cast_sub hij]

end PathPrinting.GraphFlow
