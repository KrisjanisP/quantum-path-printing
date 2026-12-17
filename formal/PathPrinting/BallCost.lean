module

public import PathPrinting.BallSupply
public import PathPrinting.BallPrint

@[expose] public section
noncomputable section
namespace PathPrinting.Balls
open Locality SimpleGraph Slots Paid

variable {V : Type} [Fintype V] {G : SimpleGraph V} {s t : V} {p : G.Walk s t}
  {b A N : ℕ} {α M : ℝ} {c : V → ℕ} {P : Settings}
  {f : Span p.length → V → ℝ}

namespace Settings

def levelsPrice (P : Settings) (b : ℕ) (α : ℝ) (N d : ℕ) (M : ℝ) :=
  P.factor * (rate P.bits P.shots (P.radius b α) P.θ *
    (Real.sqrt d * Real.sqrt (overlap N (P.radius b α) (P.θ/4) P.γ * M)))

def heightCap (P : Settings) (N : ℕ) := depth (fraction P.γ) N

def price (P : Settings) (b : ℕ) (α : ℝ) (N d : ℕ) (M : ℝ) :=
  (P.heightCap N:ℝ)^2 * P.levelsPrice b α N d M

theorem price_mono (P : Settings) (b : ℕ) (α : ℝ) (N : ℕ) {d K : ℕ} (h : d ≤ K)
    (M : ℝ) : P.price b α N d M ≤ P.price b α N K M := by
  have hf : 0 ≤ P.factor := by unfold factor; positivity
  have hr : 0 ≤ rate P.bits P.shots (P.radius b α) P.θ := by unfold rate; positivity
  unfold price levelsPrice
  gcongr

theorem Ready.level (h : P.Ready b A α) (hp : Profiles p (P.radius b α) (P.θ/4) P.γ f)
    (hm : OnePin.mass (cut G s (weight c)) ≤ M)
    (S : Finset (Span p.length)) (hs : Separate S) :
    ∑ I ∈ S, P.factor*P.fee b α c f I ≤ P.levelsPrice b α (Fintype.card V) p.length M := by
  have hu := P.radius_one b α
  have hg := P.pos
  have ht := h.positive
  have ho : 0 ≤ overlap (Fintype.card V) (P.radius b α) (P.θ/4) P.γ := by
    unfold overlap
    positivity
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by unfold factor; positivity)
  refine (hp.level_cost P.bits P.shots P.θ (weight c) (weight_nonneg _) S hs).trans ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hm ho)) (by positivity))
    (by unfold rate; positivity)

theorem Ready.capped (h : P.Ready b A α)
    (hm : OnePin.mass (cut G s (weight c)) ≤ M) {d : ℕ} (hd : d ≤ N)
    (hk : 4*P.radius b α/P.θ * ((N:ℝ)*M) ≤ (Calibration.clock P.clocks)^2) :
    P.cap b α G s c d := by
  have ht := h.positive
  have hu := P.radius_one b α
  have hn : 0 ≤ OnePin.mass (cut G s (weight c)) :=
    Finset.sum_nonneg fun v _ => cut_nonneg G s _ (weight_nonneg _) v
  exact le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul (Nat.cast_le.mpr hd) hm hn (by positivity)) (by positivity)) hk

end Settings

theorem Promise.length (hw : Promise p b A α) : 0 < p.length ∧ p.length ≤ Fintype.card V := by
  classical
  have hp := p.isPath_of_length_eq_dist hw.shortest
  have hn := (Walk.isPath_def p).mp hp
  have hc : p.support.length ≤ Fintype.card V :=
    (List.toFinset_card_of_nodup hn).symm.trans_le (Finset.card_le_univ _)
  have hne := (hw.deletion 0 (Nat.zero_le _)).distinct
  have hd : G.dist s t ≠ 0 := dist_ne_zero_iff_ne_and_reachable.mpr ⟨hne,p.reachable⟩
  rw [Walk.length_support] at hc
  have := hw.shortest
  omega

variable [LinearOrder V]

/-- Sum actual node invoices over the two nested recursions. The cost
is in controlled walk powers with exact classical exploration. -/
theorem Promise.price (hw : Promise p b A α) (h : P.Ready b A α) (hc : Capacity G c)
    (hm : OnePin.mass (cut G s (weight c)) ≤ M)
    (hcap : P.cap b α G s c p.length) (hL : 4*(p.length:ℝ) ≤ (2:ℝ)^P.levels) :
    let N := Fintype.card V
    Meets (printPath (P.ask G c b A α) (P.heightCap N) s t) (Shortest G s t)
      (P.price b α N p.length M) ((P.heightCap N:ℝ)*(2*p.length*P.risk)) := by
  have hg : P.γ ≤ 1 := h.small.trans
    (threshold_bounds hw.pos hw.small (hw.radius.trans hw.bound) b).2
  obtain ⟨f,hp⟩ := path_profiles p (p.isPath_of_length_eq_dist hw.shortest)
    (hw.resists h.small) P.pos hg (P.radius_one b α)
    (by linarith [h.positive] : 0 < P.θ/4) (by linarith [h.upper])
  have hh : 0 < fraction P.γ := by have := P.pos; unfold fraction; positivity
  exact (hw.reliable h hc hp hcap hL).print hh hw.length.1 hw.length.2 (h.level hp hm)

end PathPrinting.Balls
