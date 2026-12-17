module

public import PathPrinting.BallWindow
public import PathPrinting.MiddleIndices
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section
noncomputable section
namespace PathPrinting.Balls
open SimpleGraph GraphFlow
open scoped GraphFlow

def boundaryRadius (b : ℕ) := 2*(2*b+1)
def gapSize (b : ℕ) := 2*b+3
def minimumLength (b : ℕ) (α : ℝ) :=
  ⌈100*((gapSize b:ℝ)+boundaryRadius b)/α⌉₊
def volumeRadius (b : ℕ) (α : ℝ) := ⌈10000*(b:ℝ)/α⌉₊

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {s t x y : V}
  {i j k b A : ℕ} {p : G.Walk s t} {α : ℝ}

/-- The two graph promises at every vertex of a fixed shortest path.
Deleting a ball removes all incident edges, retaining isolated vertices. -/
structure Promise (p : G.Walk s t) (b A : ℕ) (α : ℝ) : Prop where
  shortest : p.length = G.dist s t
  pos : 0 < α
  small : α ≤ 1
  radius : 1 ≤ b
  bound : b ≤ A
  volume : ∀ k ≤ p.length, (vertices G (p.getVert k) (volumeRadius b α)).card ≤ A
  deletion : ∀ k ≤ p.length,
    ResistanceGE (remove G (p.getVert k) b) s t ((1+α)*p.length)

theorem Promise.volume_le (H : Promise p b A α) (hk : k ≤ p.length)
    {r : ℕ} (hr : r ≤ volumeRadius b α) : (vertices G (p.getVert k) r).card ≤ A := by
  refine (Finset.card_le_card ?_).trans (H.volume k hk)
  intro v hv
  exact (mem_vertices _ _ _ _).mpr (((mem_vertices _ _ _ _).mp hv).mono hr)

theorem Promise.radius_le (H : Promise p b A α) : b+1 ≤ volumeRadius b α := by
  apply Nat.cast_le (α := ℝ) |>.mp
  apply le_trans _ (Nat.le_ceil _)
  rw [le_div_iff₀ H.pos,Nat.cast_add,Nat.cast_one]
  have hr : (1:ℝ) ≤ b := by exact_mod_cast H.radius
  nlinarith [H.small]

theorem Promise.incident_le (H : Promise p b A α) (hk : k ≤ p.length) :
    (incident G (p.getVert k) b).card ≤ A^2 :=
  (incident_card _ _ _).trans (Nat.pow_le_pow_left (H.volume_le hk H.radius_le) _)

def Middle (i j k : ℕ) :=
  i ≤ k ∧ k ≤ j ∧ j-i ≤ 3*(k-i) ∧ j-i ≤ 3*(j-k)

theorem long_bounds (ha : 0 < α) (ha' : α ≤ 1)
    {d : ℕ} (hl : minimumLength b α ≤ d) :
    12*gapSize b ≤ d ∧ 3*(boundaryRadius b+b) < d ∧
      8*(boundaryRadius b:ℝ) ≤ α*d := by
  have h : 100*((gapSize b:ℝ)+boundaryRadius b) ≤ α*d := by
    rw [mul_comm α]
    exact (div_le_iff₀ ha).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr hl))
  have hn : 100*(gapSize b+boundaryRadius b) ≤ d := by
    exact_mod_cast h.trans (mul_le_of_le_one_left (by positivity) ha')
  have hg : 0 ≤ (gapSize b : ℝ) := Nat.cast_nonneg _
  have ht : 0 ≤ (boundaryRadius b : ℝ) := Nat.cast_nonneg _
  refine ⟨by omega,?_,by linarith⟩
  unfold gapSize boundaryRadius at *
  omega

namespace Promise
variable (H : Promise p b A α)
  (hj : j ≤ p.length) (hl : minimumLength b α ≤ j-i)
  (hx : near G (p.getVert i) (boundaryRadius b) x)
  (hy : near G (p.getVert j) (boundaryRadius b) y)
include H hj hl hx hy

theorem separated : x ≠ y ∧ G.Reachable x y ∧ G.dist x y ≤ j-i+2*boundaryRadius b := by
  have ht := (long_bounds H.pos H.small hl).2.1
  obtain ⟨h,h'⟩ := interval_distance H.shortest (by omega) hj hx hy
  exact ⟨(dist_ne_zero_iff_ne_and_reachable.mp (by omega : G.dist x y ≠ 0)).1,h⟩

theorem original_energy {N : Flow.Net V G.edgeSet} (hN : IsOrientation G N)
    {F : G.edgeSet → ℝ} (hf : Flow.Electric N x y F) :
    Flow.energy F ≤ (1+α/4)*((j-i : ℕ):ℝ) := by
  obtain ⟨_,hr,hd⟩ := H.separated hj hl hx hy
  obtain ⟨w,hw,hw'⟩ := hr.exists_path_of_dist
  obtain ⟨q,hq,he,_,_⟩ := exists_path_flow G N hN w hw
  have hq' := he.trans_le (show (w.length : ℝ) ≤ ↑(j-i+2*boundaryRadius b : ℕ) by
    exact_mod_cast hw'.trans_le hd)
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hq'
  linarith [Flow.residual_identity hf hq,Flow.energy_nonneg (fun e => q e - F e),
    (long_bounds H.pos H.small hl).2.2]

/-- Keep the stronger additive deletion margin, then specialize it to
the multiplicative gap needed by the middle energy calculation. -/
theorem local_ball (hk : Middle i j k) :
    let H' := remove G (p.getVert k) b
    let d := ((j-i : ℕ):ℝ)
    ResistanceGE H' x y (d+α*p.length-2*boundaryRadius b) ∧
    (1+α/2)*d ≤ d+α*p.length-2*boundaryRadius b ∧
    ResistanceGE H' x y ((1+α/2)*d) := by
  intro H' d
  obtain ⟨hxy,_,_⟩ := H.separated hj hl hx hy
  obtain ⟨_,ht,hle⟩ := long_bounds H.pos H.small hl
  obtain ⟨hik,hkj,h₁,h₂⟩ := hk
  have hd : 0 < d := by unfold d; exact_mod_cast (show 0 < j-i by omega)
  have hα := H.pos
  have hgap : (1+α/2)*d ≤ d+α*p.length-2*boundaryRadius b := by
    have hdp : d ≤ p.length := by unfold d; exact_mod_cast (show j-i ≤ p.length by omega)
    change 8*(boundaryRadius b:ℝ) ≤ α*d at hle
    linarith [mul_le_mul_of_nonneg_left hdp hα.le]
  have hpos : 0 < (1+α/2)*d := by positivity
  have hl' : 0 < (1+α)*p.length := by
    have hp : 0 < p.length := by omega
    positivity
  obtain ⟨N,hN⟩ := exists_orientation G
  let S := incident G (p.getVert k) b
  have hlow (f : G.edgeSet → ℝ) (hf : Flow.UnitFlow N x y f) (hz : ∀ e ∈ S, f e = 0) :
      d+α*p.length-2*boundaryRadius b ≤ Flow.energy f := by
    have he := local_flow H.shortest hN hj (by omega : i+boundaryRadius b+b < k)
      (by omega) hx hy hl' (H.deletion k (by omega)) hf hz
    unfold d
    rw [Nat.cast_sub (by omega : i ≤ j)]
    linarith
  exact ⟨(resistanceGE_delete_finset_iff G N hN hxy (hpos.trans_le hgap) S).mpr hlow,
    hgap,(resistanceGE_delete_finset_iff G N hN hxy hpos S).mpr
      (fun f hf hz => hgap.trans (hlow f hf hz))⟩

end Promise
end PathPrinting.Balls
