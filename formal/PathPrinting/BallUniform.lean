module

public import PathPrinting.BallDeadline
public import PathPrinting.BallLimit

@[expose] public section
noncomputable section
namespace PathPrinting.Balls
open Locality SimpleGraph Slots Paid

variable {V : Type} [Fintype V] [LinearOrder V] {b A : ℕ} {α M δ : ℝ}

namespace Settings

def coefficient (P : Settings) (b : ℕ) (α : ℝ) (N : ℕ) :=
  (P.heightCap N:ℝ)^2 * P.factor * rate P.bits P.shots (P.radius b α) P.θ *
    Real.sqrt (overlap N (P.radius b α) (P.θ/4) P.γ)

theorem Ready.price_eq {P : Settings} (h : P.Ready b A α) (N d : ℕ) (M : ℝ) :
    P.price b α N d M = P.coefficient b α N * Real.sqrt ((d:ℝ)*M) := by
  have hu := P.radius_one b α
  have ht := h.positive
  have hg := P.pos
  have ho : 0 ≤ overlap N (P.radius b α) (P.θ/4) P.γ := by unfold overlap; positivity
  unfold price coefficient levelsPrice
  rw [Real.sqrt_mul ho,Real.sqrt_mul (Nat.cast_nonneg _)]
  ring

end Settings

/-- Choose the numerical schedule before the graph and its terminals.
The hidden path appears only in the success hypothesis. At every K
the truncated walk-power invoice is bounded, including faulty branches.
The component mass cap need not cover any other component. Classical
neighborhood enumeration and table operations here are exact primitives. -/
theorem ball_power (V : Type) [Fintype V] [LinearOrder V]
    (hb : 1 ≤ b) (hA : b ≤ A) (ha : 0 < α) (ha' : α ≤ 1) (M δ : ℝ) (hd : 0 < δ) :
    let N := Fintype.card V
    ∃ P : Settings, P.Ready b A α ∧ threshold b A α < 2*P.γ ∧
      P.heightCap N ≤ maxDepth A α N ∧
      ∀ (G : SimpleGraph V) (s t : V) (c : V → ℕ) (K : ℕ),
        let law := P.program G c b A α s t K M
        let C := P.coefficient b α N
        Bound law ⌈C * Real.sqrt ((K:ℝ)*M)⌉₊ ∧
        (Capacity G c → OnePin.mass (cut G s (weight c)) ≤ M →
          G.dist s t ≤ K → (∃ p : G.Walk s t, Promise p b A α) →
          Meets law (Forest.Printed G s t) (C * Real.sqrt ((G.dist s t:ℝ)*M)) δ) := by
  intro N
  obtain ⟨P,h,hγ,hL,hcap,hrisk⟩ := plan_limit hb hA ha ha' N M δ hd
  refine ⟨P,h,hγ,depth_le hb hA ha ha' hγ N,?_⟩
  intro G s t c K law C
  constructor
  · have hh := P.bound G c b A α s t K M
    rw [h.price_eq] at hh
    exact hh
  · rintro hc hm hk ⟨p,hp⟩
    have hn : (p.length:ℝ) ≤ N := by exact_mod_cast hp.length.2
    have hs := hp.deadline h hc hm (h.capped hm hp.length.2 hcap)
      (le_trans (by linarith : 4*(p.length:ℝ) ≤ 4*N) hL) hk
    dsimp only at hs
    rw [h.price_eq,hp.shortest] at hs
    apply hs.weaken (fun _ q => q) le_rfl
    rw [← hp.shortest]
    have := h.nonneg
    exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hn (by norm_num : (0:ℝ) ≤ 2)) this) (by positivity)) hrisk

end PathPrinting.Balls
