module

public import PathPrinting.BudgetDepth

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Prefix
open SimpleGraph GraphFlow

variable {V : Type} [Fintype V]

def bill (f : Visit V → ℝ) : Prefix V → SimpleGraph V → V → V → ℝ
  | .stop b, D, x, y => if b then f ⟨D,x,y⟩ else 0
  | .branch b u v l r, D, x, y =>
    (if b then f ⟨D,x,y⟩ else 0) +
      bill f l (D.deleteEdges {s(u,v)}) x u + bill f r (D.deleteEdges {s(u,v)}) v y

omit [Fintype V] in
theorem bill_eq (f : Visit V → ℝ) (t : Prefix V) (D : SimpleGraph V) (x y : V)
    (n : ℕ) (h : ∀ k ≥ n, t.layer k D x y = []) :
    bill f t D x y = ∑ k ∈ Finset.range n, ((t.layer k D x y).map f).sum := by
  induction t generalizing D x y n with
  | stop b =>
    cases n with
    | zero =>
      have h0 := h 0 (by omega)
      cases b <;> simp [bill, layer, marked] at h0 ⊢
    | succ n =>
      cases b <;> simp [bill, Finset.sum_range_succ', layer, marked]
  | branch b u v l r il ir =>
    cases n with
    | zero =>
      have h0 := h 0 (by omega)
      have hl : ∀ k ≥ 0, l.layer k (D.deleteEdges {s(u,v)}) x u = [] := by
        intro k hk
        have hh := h (k+1) (by omega)
        simp [layer] at hh
        exact hh.1
      have hr : ∀ k ≥ 0, r.layer k (D.deleteEdges {s(u,v)}) v y = [] := by
        intro k hk
        have hh := h (k+1) (by omega)
        simp [layer] at hh
        exact hh.2
      rw [bill, il _ _ _ 0 hl, ir _ _ _ 0 hr]
      cases b <;> simp [layer, marked] at h0 ⊢
    | succ n =>
      have hl : ∀ k ≥ n, l.layer k (D.deleteEdges {s(u,v)}) x u = [] := by
        intro k hk
        have hh := h (k+1) (by omega)
        simp [layer] at hh
        exact hh.1
      have hr : ∀ k ≥ n, r.layer k (D.deleteEdges {s(u,v)}) v y = [] := by
        intro k hk
        have hh := h (k+1) (by omega)
        simp [layer] at hh
        exact hh.2
      rw [bill, il _ _ _ n hl, ir _ _ _ n hr, Finset.sum_range_succ']
      cases b <;> simp [layer, marked, Finset.sum_add_distrib, add_comm, add_assoc]

variable {D : SimpleGraph V} {x y : V} {p : D.Walk x y}
  {R : Rules} {μ η : ℝ} {t : Prefix V}

theorem Valid.bill_le (h : t.Valid η R D x y) (hp : Witness p μ)
    (hm : 0 < μ) (hm' : μ ≤ 1) (hr : margin R.q R.γ ≤ 1)
    (hr' : 0 < margin R.q R.γ) {n : ℕ} (hn : p.length ≤ n)
    (f : Visit V → ℝ) {B : ℝ}
    (hb : ∀ k, ((t.layer k D x y).map f).sum ≤ B) :
    bill f t D x y ≤ (levels R n : ℝ) * B := by
  rw [bill_eq f t D x y (levels R n) (fun k hk => h.empty hp hm hm' hr hr' hn hk)]
  calc
    _ ≤ ∑ _k ∈ Finset.range (levels R n), B := Finset.sum_le_sum (by intro k hk; exact hb k)
    _ = (levels R n : ℝ) * B := by simp

end PathPrinting.Electrical.Prefix
