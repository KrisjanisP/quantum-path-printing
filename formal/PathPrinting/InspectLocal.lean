module

public import PathPrinting.InspectProfile
public import PathPrinting.InspectPrice

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Inspection
open Kruskal Electrical SimpleGraph Balls Paid
open scoped GraphFlow

def effort (P : Settings) (M : ℝ) :=
  (P.shots:ℝ)*(12*((P.bits:ℝ)+2)*Real.sqrt M)

variable {V : Type} [Fintype V] {T D G E : SimpleGraph V} {c : V → ℕ} {a b u v : V}
    {P : Settings} {H L j : ℕ} {A : ℝ} {p : T.Walk a b}

/-- Local ceiling for all subprobes of one piece. The same profile
pays at L for the prefix and at 4L for a full-graph deletion. -/
def Shade (P : Settings) (c : V → ℕ) (D : SimpleGraph V) (L : ℕ)
    (p : T.Walk a b) (A : ℝ) : Prop :=
  ∃ (f : V → ℝ) (M : ℝ), (∀ v ∈ p.support, f v = 1) ∧
    PathEnergy.energy D f ≤ P.θ/(16*L) ∧ 1 ≤ M ∧
    16*(L:ℝ)*OnePin.normSq (weight c) f ≤ P.θ*M ∧
    M ≤ (Calibration.clock P.clocks)^2 ∧ effort P M ≤ A

theorem Shade.nonneg (h : Shade P c D L p A) : 0 ≤ A := by
  obtain ⟨_,_,_,_,_,_,_,h⟩ := h
  exact le_trans (by unfold effort; positivity) h

theorem batch_nonneg (h : Precision P) : 0 ≤ P.batchRisk := by
  have := h.risk
  unfold Settings.batchRisk
  positivity

variable [DecidableEq V]

theorem Shade.test (h : Shade P c D L p A) (hP : Precision P) (hc : Capacity G c)
    (hd : D ≤ G) (he : E ≤ D) (hh : 1 ≤ H) (hl : H ≤ 4*L) (hθ : 2*P.θ < 1/24)
    (hu : u ∈ p.support) (hv : v ∈ p.support) (hne : u ≠ v) :
    Meets (measure P c H E u v) (Test E u v H) A P.batchRisk := by
  obtain ⟨f,M,hf,henergy,hm,hcost,hmax,hA⟩ := h
  have hH : (0:ℝ) < H := by exact_mod_cast hh
  have hle : 4*(H:ℝ) ≤ 16*L := by
    have h' : (H:ℝ) ≤ 4*L := by exact_mod_cast hl
    linarith
  have hE := (ClockReuse.energy_mono E D f he).trans (henergy.trans
    (div_le_div_of_nonneg_left hP.pos.le (by positivity) hle))
  have hM := (mul_le_mul_of_nonneg_right hle (OnePin.norm_nonneg _ f (weight_nonneg c))).trans hcost
  rw [measure,ite_eq_right hne]
  have hr := reading hP hc (he.trans hd) hh (hf u hu) (hf v hv) hE hm hM hmax
  exact (hr.weaken (fun _ z => z) hA le_rfl).send (fun _ z => test_spec hne hh hθ z)

namespace Chart
variable {z : Chart V} {p : (tree E z.key).Walk a b}

theorem correct (h : Shade P c D (z.size j) p A) (hP : Precision P) (hc : Capacity G c)
    (hd : D ≤ G) (he : E ≤ D) (hθ : 2*P.θ < 1/24) (hz : Fits E z.key z.d z.decode)
    (hp : p.IsPath) (hh : 1 ≤ z.size j) (hl : p.length ≤ z.size j) :
    Answers E z.key (z.read P c E j) p A P.batchRisk := by
  intro u v q hq k
  by_cases hne : u = v
  · rw [read,measure,ite_eq_left hne]
    exact ret_meets (iff_of_true rfl (hne ▸ Reachable.rfl)) h.nonneg (batch_nonneg hP)
  have hr := h.test hP hc hd ((below_le E z.key k).trans he) hh (by omega) hθ
    (hq.support_subset q.start_mem_support) (hq.support_subset q.end_mem_support) hne
  have hlen : q.length ≤ z.size j := by
    obtain ⟨l,r,hq⟩ := hq
    rw [hq,Walk.length_append,Walk.length_append] at hl
    omega
  exact hr.weaken (fun _ ht => exact_test hz.inj (Walk.isPath_of_isSubwalk hq hp) hlen ht)
    le_rfl le_rfl

def price (z : Chart V) (A : ℝ) := ((z.d:ℝ)+1)*A

omit [Fintype V] [DecidableEq V] in
theorem price_ge (z : Chart V) (ha : 0 ≤ A) : A ≤ z.price A := by
  rw [price,add_mul,one_mul]
  exact le_add_of_nonneg_left (by positivity)

theorem local_checks (h : Shade P c D (z.size j) p A) (hP : Precision P) (hc : Capacity G c)
    (hd : D ≤ G) (he : E ≤ D) (hθ : 2*P.θ < 1/24) (hz : Fits E z.key z.d z.decode)
    (hp : p.IsPath) (hh : 1 ≤ z.size j) (hl : p.length ≤ z.size j) :
    Pivots (z.gauge P c D E) j p (z.price A) (z.price P.batchRisk) ∧
    Probes (z.gauge P c D E) D j p (z.price A) (z.price P.batchRisk) := by
  have hr := correct h hP hc hd he hθ hz hp hh hl
  constructor
  · intro u v q hq hne
    exact pivot_meets hz (Walk.isPath_of_isSubwalk hq hp) hne (batch_nonneg hP) (hr.sub hq)
  intro u v q hq hne e _
  have ht := h.test hP hc hd (D.deleteEdges_le {e}) (H := 4*z.size j) (by omega) le_rfl hθ
    (hq.support_subset q.start_mem_support) (hq.support_subset q.end_mem_support) hne
  have hlen : q.length ≤ z.size j := by
    obtain ⟨l,r,hq⟩ := hq
    rw [hq,Walk.length_append,Walk.length_append] at hl
    omega
  refine ⟨z.size j,by exact_mod_cast hlen,?_⟩
  rw [Nat.cast_mul,Nat.cast_ofNat] at ht
  exact ht.weaken (fun _ z => z) (z.price_ge h.nonneg) (z.price_ge (batch_nonneg hP))

end Chart
end PathPrinting.Blocks.Inspection
