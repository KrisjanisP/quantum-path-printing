module

public import PathPrinting.ParityProbe

@[expose] public section
namespace PathPrinting.Hidden.Parity
variable {r q b T : ℕ} {I A R : Type} {O : Board r q b → I → A}
    {answer : Board r q b → R}

/-- For a fixed column the same reference reply can solve at most one
row, even if a successful answer carries additional input-dependent data. -/
theorem one_guess (ha : Reveals answer) (x : Base r q b) (v : R) :
    ∑ k : Key r q b, win v (answer (trial (x,k))) ≤ (q:ℝ)*b := by
  classical
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  apply le_trans _ (show ∑ _ : Site q b, (1:ℝ) ≤ q*b by simp)
  refine Finset.sum_le_sum fun a _ => ?_
  unfold win
  rw [Finset.sum_boole]
  have hl : (Finset.univ.filter fun i : Row r => v = answer (trial (x,i,a))).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    by_contra hne
    exact ha _ _ _ _ (plant_full x.property i a.1) (plant_full x.property j a.1) hne
      ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2)
  exact_mod_cast hl

theorem tree_sum (p : Access O) (ha : Reveals answer) (t : Tree I A R T) :
    ∑ z : Base r q b × Key r q b, win (t.run (O (trial z))) (answer (trial z)) ≤
      (Fintype.card (Base r q b):ℝ)*((q:ℝ)*b+2*T) := by
  apply (Finset.sum_le_sum (s := Finset.univ) fun z _ => win_le p t answer z).trans
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Equiv.sum_comp (exchange r q b) (hit p t)]
  have hh : ∑ z, hit p t z ≤ (Fintype.card (Base r q b):ℝ)*T := by
    rw [Fintype.sum_prod_type]
    exact (Finset.sum_le_sum fun x _ => hit_sum p t x).trans (by simp)
  have hw : ∑ z : Base r q b × Key r q b, win (t.run (O z.1.val)) (answer (trial z)) ≤
      (Fintype.card (Base r q b):ℝ)*((q:ℝ)*b) := by
    rw [Fintype.sum_prod_type]
    exact (Finset.sum_le_sum fun x _ => one_guess ha x (t.run (O x.val))).trans (by simp)
  linarith

/-- Only the planted boards carry a success promise. The all-odd
reference runs are defined because the strategy is a bounded tree. -/
theorem classical_bound (p : Access O) (hr : 0 < r) (hq : 0 < q) (hb : 0 < b)
    (ha : Reveals answer) (d : PMF (Tree I A R T))
    (h : ∀ x w, Full x w → Wins d (O x) (answer x)) : r*q*b ≤ 6*T := by
  obtain ⟨x,hx⟩ := blank_exists r hq hb
  have : Nonempty (Base r q b × Key r q b) :=
    ⟨⟨⟨x,hx⟩,(false,⟨0,hr⟩),⟨0,hq⟩,⟨0,hb⟩⟩⟩
  have ht := Tree.randomized (fun z : Base r q b × Key r q b => O (trial z))
    (fun z => answer (trial z)) ((r:ℝ)*q*b) 1 (by positivity)
    (fun t => by
      have hu : (q:ℝ)*b ≤ r*q*b := by
        exact_mod_cast Nat.mul_le_mul_right b (Nat.le_mul_of_pos_left q hr)
      simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat,mul_one]
      apply (mul_le_mul_of_nonneg_left (tree_sum p ha t) (by positivity : 0 ≤ 2*((r:ℝ)*q*b))).trans
      calc
        _ ≤ 2*((r:ℝ)*q*b) * (Fintype.card (Base r q b)*((r:ℝ)*q*b+2*T)) := by gcongr
        _ = _ := by ring)
    d (fun z => h _ _ (plant_full z.1.property z.2.1 z.2.2.1))
  rw [mul_one] at ht
  exact_mod_cast ht

end PathPrinting.Hidden.Parity
