module

public import PathPrinting.MaskScale
public import PathPrinting.MaskRoll

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Thin
open Forest

def index (n d : ℕ) (u : Sym2 (Fin n) × Fin d) : ℕ :=
  (finProdFinEquiv (finProdFinEquiv (sortedEnds u.1),u.2)).val

theorem index_inj (n d : ℕ) : Function.Injective (index n d) := by
  intro u v h
  have he := finProdFinEquiv.injective (Fin.ext h :
    finProdFinEquiv (finProdFinEquiv (sortedEnds u.1),u.2) =
    finProdFinEquiv (finProdFinEquiv (sortedEnds v.1),v.2))
  have hs : sortedEnds u.1 = sortedEnds v.1 :=
    finProdFinEquiv.injective (congrArg Prod.fst he)
  have h₂ := congrArg Prod.snd he
  refine Prod.ext ?_ h₂
  rw [← namedEnds_sorted,← namedEnds_sorted] at hs
  exact (namedEnds_spec _).symm.trans (by rw [hs,namedEnds_spec])

def fieldBits (n d g T : ℕ) := Nat.clog 2 (n*n*d) + 6*g + 5*T
def digits (n d g T : ℕ) := fieldBits n d g T + fieldBits n d g T
def allowance (g T : ℕ) := 2^g*(T/g+1)^2*2^g

private theorem width_fit (m g T : ℕ) (hg : 1 ≤ g) :
    m+g+2*(T/g+1)*(g+1)+g*(T/g+1) ≤ m+6*g+5*T := by
  have h₁ := Nat.mul_div_le T g
  have h₂ := Nat.div_le_self T g
  nlinarith

/-- Take moment half-order floor(T/g)+1. Even though the relative
tolerance costs g bits, the seed width is linear in T and g. -/
theorem edge_layer (n d g T : ℕ) (hd : 1 ≤ d) (hg : d+1 ≤ g) :
    ∃ b : Mask n (digits n d g T),
      Layer b (1-(1/2:ℝ)^d+1/2^g) (2/2^g) (2/(2:ℝ)^T) (allowance g T) := by
  have hi (u) : index n d u < 2^Nat.clog 2 (n*n*d) :=
    (finProdFinEquiv (finProdFinEquiv (sortedEnds u.1),u.2)).isLt.trans_le
      (Nat.le_pow_clog (by decide) _)
  have h₀ : 1 ≤ g := by omega
  obtain ⟨b,hb⟩ := mask_scale (index n d) (index_inj n d) hi hd hg
    (Nat.le_add_left 1 (T/g)) h₀ (width_fit _ g T h₀)
  have hδ : (2:ℝ)/2^(g*(T/g+1)) ≤ 2/2^T :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_right₀ (by norm_num) (Nat.lt_mul_div_succ T h₀).le)
  exact ⟨b,hb.rate,hb.rel,hb.risk.trans hδ,hb.stays,fun s => (hb.tail s).trans hδ⟩

end PathPrinting.Blocks.Thin
