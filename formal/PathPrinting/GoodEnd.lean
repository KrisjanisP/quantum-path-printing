module

public import PathPrinting.GoodLast

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph GraphFlow Flow Confidence

variable {V : Type} [Fintype V] {G : SimpleGraph V} {x y u : V}
  {p : G.Walk x y} {N : Net V G.edgeSet} {e : G.edgeSet} {R : Rules}
  {i : ℕ} {B M δ γ : ℝ} {read : V × V → PMF (ℝ × ℝ)}

/-- In contrast to soundness alone, completeness needs an upper bound
on the *actual* final scale, even when selected at random. -/
def EndBound (p : G.Walk x y) (e : G.edgeSet) (u : V) (γ : ℝ)
    (read : V × V → PMF (ℝ × ℝ)) (δ : ℝ) : Prop :=
  ∀ (s : V × V) (l : G.Walk s.1 s.2), l.IsSubwalk p → 0 < l.length →
    miss (read s) (fun z => ∃ H ε, H ≤ 16*l.length/γ ∧ FinalRead l e u H ε z.1 z.2) ≤ δ

theorem EndBound.sound (h : EndBound p e u γ read δ) : EndSound p e u read δ := by
  intro s l hl hn
  exact (miss_mono (fun _ ⟨H,ε,_,hz⟩ => ⟨H,ε,hz⟩)).trans (h s l hl hn)

theorem Rules.Fit.small_product (hf : R.Fit) {n r H : ℝ} (hb : B < R.B₀)
    (hn : 0 ≤ n) (hl : n ≤ R.D*B) (hd : n-r < R.ξ*B)
    (hH : 0 < H) (hu : H ≤ 16*n/R.γ) : (n-r)*(8*H+n) ≤ 1 := by
  have hl' := hl.trans (mul_le_mul_of_nonneg_left hb.le hf.distance.le)
  have ht := hu.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hl' (by norm_num)) hf.gamma.le)
  have hp := mul_le_mul_of_nonneg_left hb.le hf.loss.le
  have hB := pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num : (0:ℝ) < 128) hf.wide)
    hf.band.le
  exact (mul_le_mul (hd.le.trans hp) (by linarith) (by positivity)
    (mul_nonneg hf.loss.le hB.le)).trans hf.product

theorem EndBound.accept (h : EndBound p e (p.getVert i) R.γ read δ)
    (hpr : Protected p N e R.D B R.ξ R.q M i) (hp : p.length = G.dist x y)
    (ho : IsOrientation G N) (hf : R.Fit) (s : Option (V × V)) (hs : Ready p i R B s) :
    miss (decidePair (p.getVert i) read s) (fun b => b = true) ≤ δ := by
  classical
  cases s with
  | none => exact False.elim hs
  | some s =>
    obtain ⟨l,j,hl,hj,hlen⟩ := hs
    have hpath := Walk.isPath_of_isSubwalk hl (p.isPath_of_length_eq_dist hp)
    obtain ⟨F,hF,_⟩ := exists_electric_le_path G N ho l hpath
    have hadj := p.adj_getVert_succ hpr.1.1
    rw [decidePair,miss,PMF.toOuterMeasure_map_apply]
    apply le_trans _ (h s l hl (Nat.zero_le j |>.trans_lt hj.1))
    apply miss_mono
    rintro z ⟨H,ε,hu,hz⟩
    apply decide_eq_true_iff.mpr
    apply hz.bypass ho hpath hpr.2.2.1 hadj (hj.forward hadj) hF (B := B) (M := M)
    rcases hlen with ⟨hb,hn⟩ | hn
    · exact Or.inr (hf.small_product hb (Nat.cast_nonneg _) hn
        (hpr.loss hp hl hj hn hF) hz.pos hu)
    · exact Or.inl ⟨short_enough hf.gamma hf.unit (Nat.cast_nonneg _) hn hu,hpr.2.2.2⟩

end PathPrinting.Electrical
