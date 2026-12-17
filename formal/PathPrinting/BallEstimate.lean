module

public import PathPrinting.BallPromise

@[expose] public section
noncomputable section
namespace PathPrinting.Balls
open SimpleGraph GraphFlow
open scoped GraphFlow

def nu (α : ℝ) := 1 - Real.sqrt ((1+α/4)/(1+α/2))
def middleRate (b A : ℕ) (α : ℝ) := (nu α)^2/(8*(gapSize b:ℝ)*(A:ℝ)^2)
def threshold (b A : ℕ) (α : ℝ) :=
  min (middleRate b A α) (1/((A:ℝ)*minimumLength b α))

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {s t x y : V}
  {i j b A : ℕ} {p : G.Walk s t} {α : ℝ}

def middleEdges (p : G.Walk s t) (b i j : ℕ) : Finset G.edgeSet := by
  classical
  exact Finset.univ.filter fun e => ∃ k, Middle i j k ∧ e ∈ incident G (p.getVert k) b

theorem mem_middleEdges (e : G.edgeSet) :
    e ∈ middleEdges p b i j ↔ ∃ k, Middle i j k ∧ e ∈ incident G (p.getVert k) b := by
  classical
  simp [middleEdges]

theorem threshold_bounds (ha : 0 < α) (ha' : α ≤ 1) (hA : 0 < A) (b : ℕ) :
    0 < threshold b A α ∧ threshold b A α ≤ 1 := by
  have hg : 0 < gapSize b := by unfold gapSize; omega
  have hν : 0 < nu α := by
    apply sub_pos.mpr
    rw [Real.sqrt_lt' (by norm_num : (0:ℝ) < 1),one_pow]
    exact (div_lt_one (by linarith)).mpr (by linarith)
  have h := (long_bounds ha ha' (le_refl (minimumLength b α))).1
  have hp : 0 < minimumLength b α := by omega
  constructor
  · unfold threshold middleRate
    exact lt_min (by positivity) (by positivity)
  · refine (min_le_right _ _).trans ((div_le_iff₀ (by positivity)).mpr ?_)
    rw [one_mul]
    exact_mod_cast (show 1 ≤ A*minimumLength b α from Nat.mul_pos hA hp)

/-- The first qualifying exponent gives the largest admissible inverse
power of two, losing less than a factor of two. -/
theorem dyadic_rate (ha : 0 < α) (ha' : α ≤ 1) (hA : 0 < A) (b : ℕ) :
    ∃ k : ℕ, (1/2:ℝ)^k ≤ threshold b A α ∧ threshold b A α < 2*(1/2:ℝ)^k ∧
      ∀ m : ℕ, (1/2:ℝ)^m ≤ threshold b A α → k ≤ m := by
  classical
  obtain ⟨hl,hu⟩ := threshold_bounds ha ha' hA b
  have hex : ∃ k : ℕ, (1/2:ℝ)^k ≤ threshold b A α := by
    obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one hl (by norm_num : (1/2:ℝ) < 1)
    exact ⟨k,hk.le⟩
  refine ⟨Nat.find hex,Nat.find_spec hex,?_,fun _ h => Nat.find_min' hex h⟩
  cases he : Nat.find hex with
  | zero => rw [pow_zero]; linarith
  | succ k =>
    have h := lt_of_not_ge (Nat.find_min hex (m := k) (by omega))
    rw [pow_succ]
    linarith

local instance : DecidableEq G.edgeSet := Classical.decEq _

theorem Promise.middle_energy (H : Promise p b A α)
    (hj : j ≤ p.length) (hl : minimumLength b α ≤ j-i)
    (hx : near G (p.getVert i) (boundaryRadius b) x)
    (hy : near G (p.getVert j) (boundaryRadius b) y)
    {N : Flow.Net V G.edgeSet} (hN : IsOrientation G N)
    {F : G.edgeSet → ℝ} (hf : Flow.Electric N x y F) :
    middleRate b A α * ((j-i : ℕ):ℝ) ≤ ∑ e ∈ middleEdges p b i j, (F e)^2 ∧
    middleRate b A α * ((j-i : ℕ):ℝ) ≤ Flow.energy F := by
  classical
  have hg : 0 < gapSize b := by unfold gapSize; omega
  have hd := (long_bounds H.pos H.small hl).1
  have hpos : 0 < j-i := by omega
  obtain ⟨K,hK,hs,hcount⟩ := spaced_indices hg hd
  let S := fun k => incident G (p.getVert k) b
  have hdis : (↑K : Set ℕ).PairwiseDisjoint S := by
    intro a ha c hc hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact incident_disjoint p H.shortest (hs a ha c hc hlt) ((hK c hc).2.1.trans hj)
    · exact (incident_disjoint p H.shortest (b := b) (hs c hc a ha hgt)
        ((hK a ha).2.1.trans hj)).symm
  have hcard : ∀ k ∈ K, ((S k).card : ℝ) ≤ (A:ℝ)^2 := by
    intro k hk
    exact_mod_cast H.incident_le ((hK k hk).2.1.trans hj)
  have hxy := (H.separated hj hl hx hy).1
  have hA : 0 < A := H.radius.trans H.bound
  have hα := H.pos
  obtain ⟨hmid,hfull⟩ := Flow.ball_middle_energy hxy hf.1 K S hα
    (by exact_mod_cast hpos : (0:ℝ) < ↑(j-i : ℕ)) (by exact_mod_cast hA)
    (by exact_mod_cast hg) hdis hcard hcount (H.original_energy hj hl hx hy hN hf)
    (fun k hk => (resistanceGE_delete_finset_iff G N hN hxy (by positivity) (S k)).mp
      (H.local_ball hj hl hx hy (hK k hk)).2.2)
  refine ⟨hmid.trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)),hfull⟩
  intro e he
  obtain ⟨k,hk,he⟩ := Finset.mem_biUnion.mp he
  exact (mem_middleEdges _).mpr ⟨k,hK k hk,he⟩

end PathPrinting.Balls
