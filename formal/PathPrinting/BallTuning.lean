module

public import PathPrinting.BallReadyBound
public import PathPrinting.BallOrderBound
public import PathPrinting.NeighborAccess

@[expose] public section
noncomputable section
namespace PathPrinting.Balls

variable {P : Settings} {b A N k : ℕ} {α a C M : ℝ}

theorem Settings.Planned.logarithmic (h : P.Planned b α N M
    (nodeBudget A α N ((N:ℝ)^(-a)/2))) (hg : threshold b A α < 2*P.γ)
    (hb : 1 ≤ b) (hA : b ≤ A) (ha : 0 < α) (ha' : α ≤ 1) (hn : 1 ≤ N)
    (ha0 : 0 ≤ a) (hm : M ≤ 4*(N:ℝ)^2) (hc : 0 ≤ C)
    (hbound : (A:ℝ) ≤ C*(widthLog N:ℝ)^k) :
    P.Sized b A α N ((N:ℝ)^(-a)) ∧
      P.slotRate b A α N ((N:ℝ)^(-a)) ≤ logPrice N k α a C := by
  obtain ⟨hd,h1⟩ := confidence_range hn ha0
  have hs := h.sized hb hA ha ha' hd h1 hm hg
  exact ⟨hs,hs.price.le.trans (logPrice_bound hn ha0 ha hc hbound)⟩

theorem widen_invoice {V : Type} {p : Paid V} {P : V → Prop} {Q : Prop}
    {x y k d δ : ℝ} (hk : 0 ≤ k) (hd : 0 ≤ d) (hxy : x ≤ y)
    (h : Paid.Bound p ⌈x*k⌉₊ ∧ (Q → Paid.Meets p P (x*d) δ)) :
    Paid.Bound p ⌈y*k⌉₊ ∧ (Q → Paid.Meets p P (y*d) δ) :=
  ⟨h.1.weaken (Nat.ceil_le_ceil (mul_le_mul_of_nonneg_right hxy hk)),
    fun q => (h.2 q).weaken (fun _ u => u) (mul_le_mul_of_nonneg_right hxy hd) le_rfl⟩

end PathPrinting.Balls
