module

public import PathPrinting.MaskBias
public import PathPrinting.MaskZero
public import PathPrinting.MaskMoment

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Thin
open scoped Classical

variable {Ω I F : Type} [Field F] {m d : ℕ}

def flag (b : Ω → I → Bool) (ω : Ω) (i : I) : ℝ := if b ω i then 1 else 0

def unhit (sign : Ω → I × Fin d → ℝ) (ω : Ω) (i : I) : Bool :=
  decide (∀ j, sign ω (i,j) = 1)

/-- A word of d positive signs restores an edge. The denominator of
the normalized error is the number of seed pairs, not the field size. -/
theorem field_moments [Fintype F] (χ : F → ℝ) (hz : χ 0 = 1)
    (ha : ∀ a b, χ (a+b) = χ a * χ b) (hn : ∃ t, χ t = -1)
    (hs : ∀ x, χ x = 1 ∨ χ x = -1)
    (idx : I × Fin d → ℕ) (hi : Function.Injective idx) (hm : ∀ i, idx i < m) :
    Moments (flag (unhit (bitSign χ idx))) ((1/2:ℝ)^d) ((m:ℝ)*Fintype.card F) := by
  classical
  refine ⟨?_,⟨by positivity,pow_le_one₀ (by norm_num) (by norm_num)⟩,by positivity,?_⟩
  · intro ω i
    unfold flag
    split <;> simp
  · intro s
    have h := mask_moment (bitSign χ idx) (fun _ _ => hs _)
      (E := (m:ℝ)*Fintype.card F) (by positivity) (fun t ht => by
        obtain ⟨h₁,h₂⟩ := maskBias χ hz ha hn idx hi hm t ht
        exact (abs_of_nonneg h₁).trans_le h₂) s
    simpa only [flag,unhit,decide_eq_true_iff] using h

theorem Moments.relabel {Ω' : Type} [Fintype Ω] [Fintype Ω'] {X : Ω → I → ℝ}
    {p E : ℝ} (h : Moments X p E) (e : Ω' ≃ Ω) :
    Moments (fun z => X (e z)) p E := by
  refine ⟨fun _ _ => h.bit _ _,h.rate,h.pos,fun s => ?_⟩
  rw [Fintype.card_congr e,Equiv.sum_comp e (fun z => ∏ i ∈ s, X z i)]
  exact h.joint s

end PathPrinting.Blocks.Thin
