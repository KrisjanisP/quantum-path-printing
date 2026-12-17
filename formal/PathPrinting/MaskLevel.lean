module

public import PathPrinting.MaskRemain
public import PathPrinting.MaskChance
public import PathPrinting.MaskField

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Thin
open SeedWalk Finset

variable {Ω I : Type} [Fintype Ω] [Nonempty Ω] {b : Ω → I → Bool}
    {p E D N r ν δ : ℝ} {a l k : ℕ}

/-- In one step, a true bit puts the edge back. The probability it
stays out is at most r. Counts use the same r with tolerance ν. -/
structure Layer (b : Ω → I → Bool) (r ν δ : ℝ) (a : ℕ) : Prop where
  rate : r ∈ Set.Icc (1/2:ℝ) 1
  rel : 0 ≤ ν
  risk : 0 ≤ δ
  stays : ∀ i, chance {ω | b ω i = false} ≤ r
  tail : ∀ s : Finset I,
    chance {ω | ¬ |((hits b ω s).card:ℝ) - (1-r)*s.card| ≤ a+ν*s.card} ≤ δ

theorem Moments.loss (h : Moments (flag b) p E) (i : I) :
    chance {ω | b ω i = false} ≤ 1-p+E/Fintype.card Ω := by
  classical
  have hi := h.joint {i}
  simp only [prod_singleton,card_singleton,pow_one] at hi
  have he : chance {ω | b ω i = false} = avg (fun ω => 1-flag b ω i) := by
    rw [chance_avg]
    congr 1
    funext ω
    by_cases hω : b ω i = true <;> simp [hω,flag]
  rw [he]
  simp only [avg,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one]
  have hc : 0 < (Fintype.card Ω:ℝ) := by positivity
  rw [div_le_iff₀ hc,add_mul,div_mul_cancel₀ _ hc.ne']
  linarith [(abs_sub_le_iff.mp hi).2]

theorem Moments.layer (h : Moments (flag b) p E) (hd : 0 < D) (hn : 0 < N)
    (ha : 0 < a) (hk : D*(k:ℝ)^2*N ≤ a)
    (he : E/Fintype.card Ω ≤ 1/D) (hp : 1/D ≤ p) (hp' : p ≤ 1/2) :
    Layer b (1-p+1/D) (2/D) (1/N^k+(2*D)^(2*k)*E/(Fintype.card Ω:ℝ)) a := by
  have := h.pos
  refine ⟨⟨by linarith [one_div_pos.mpr hd],by linarith⟩,by positivity,by positivity,
    fun i => (h.loss i).trans (by linarith),fun s => ?_⟩
  apply le_trans _ (h.count s hd (by positivity) hn hk)
  apply chance_mono
  intro ω hω hgood
  have h₁ := abs_sub_le_iff.mp hgood
  have h₂ : 0 ≤ (s.card:ℝ)/D := by positivity
  apply hω
  rw [abs_sub_le_iff]
  rw [div_eq_mul_inv] at h₂
  simp only [div_eq_mul_inv] at h₁ ⊢
  constructor <;> linarith [h₁.1,h₁.2]

theorem Layer.lost (h : Layer b r ν δ a) (i : I) (l : ℕ) :
    chance {w : Fin l → Ω | ¬ birth b w i < l} ≤ r^l := by
  have he : {w : Fin l → Ω | ¬ birth b w i < l} =
      {w : Fin l → Ω | ∀ j, w j ∈ {ω | b ω i = false}} := by
    ext w
    simp only [Set.mem_ofPred_eq,not_lt,← birth_end]
    exact ⟨fun h => le_antisymm (birth_le b w i) h,fun h => h.ge⟩
  rw [he,chance_all]
  apply pow_le_pow_left₀ _ (h.stays i)
  rw [chance_eq]; positivity

end PathPrinting.Blocks.Thin
