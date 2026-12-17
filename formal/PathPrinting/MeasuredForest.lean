module

public import PathPrinting.ScaleLaw

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

open SimpleGraph Hash Terminal
variable {V : Type} [Fintype V] {G : SimpleGraph V} {s t : V}

/-- The measured forest law, before imposing a global power deadline.
The stored path in the hierarchy indexes the correctness proof. -/
def measured (p : G.Walk s t) (a : ℕ) (c : V → ℕ)
    (f : V ↪ Bits (Direction.width (Fintype.card V)))
    (e : CutPacking (Fintype.card V)) (g : TagPacking (Fintype.card V)) : Paid (List V) :=
  let n := Fintype.card V
  Paid.seq (scaleCall G s t c n (2*n^2) (1/(n:ℝ)^(a+2))) fun T =>
    atScale p T (a+2) c f e g

theorem four_errors (n a : ℕ) (hn : 2 ≤ n) :
    let δ := 1/(n:ℝ)^(a+2)
    δ+(δ+(δ+δ)) ≤ 1/(n:ℝ)^a := by
  have hn' : 4 ≤ (n:ℝ)^2 := by exact_mod_cast Nat.pow_le_pow_left hn 2
  dsimp only
  rw [pow_add]
  field_simp
  linarith

theorem scale_price (p : G.Walk s t) (a : ℕ)
    (hn : 2 ≤ Fintype.card V) (ha : a+20 ≤ Nat.clog 2 (Fintype.card V))
    (W : ℕ) :
    let n := Fintype.card V
    let m := trials (Scales n) (clockCap n (2*n^2)) (1/(n:ℝ)^a)
    ((scaleCap n+1:ℕ):ℝ)*((m:ℝ)*2304)*Real.sqrt (4*p.length*W) ≤
      probeRate n * Real.sqrt ((p.length:ℝ)*W) := by
  intro n m
  obtain ⟨_,_,_,_,_,hs,hj,_⟩ := scheme_window p 0 a (by omega) ha
  have hk : scaleCap n + 1 ≤ (Nat.clog 2 n)^2 := by unfold n; nlinarith
  have hm := probe_trials hn ha (I := Scales n) (by simpa only [Scales,Fintype.card_fin] using hk) hj
  rw [mul_assoc]
  apply probe_price hk hm
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) p.length) (Nat.cast_nonneg W)]

theorem after_scale (hG : G.IsAcyclic) (p : G.Walk s t) (hp : p.IsPath) (hne : s ≠ t)
    (c : V → ℕ) (hc : ∀ v, 1 ≤ c v) (hports : ∀ v, ports G v ≤ c v)
    (hw : ∑ v, c v ≤ 2*(Fintype.card V)^2)
    (a : ℕ) (ha : a+22 ≤ Nat.clog 2 (Fintype.card V))
    (next : ℕ → Paid (List V))
    (hnext : ∀ T, 0 < T → p.length ≤ T → T ≤ 8*p.length →
      let n := Fintype.card V
      let δ := 1/(n:ℝ)^(a+2)
      Paid.Meets (next T) (· = p.support)
        ((probeRate n + sweepRate n)*Real.sqrt ((p.length:ℝ)*volume G s c)) (δ+(δ+δ))) :
    let n := Fintype.card V
    Paid.Meets ((scaleCall G s t c n (2*n^2) (1/(n:ℝ)^(a+2))).seq next) (· = p.support)
      (powerRate n * Real.sqrt ((p.length:ℝ)*volume G s c)) (1/(n:ℝ)^a) := by
  intro n
  let δ := 1/(n:ℝ)^(a+2)
  have hn : 2 ≤ n := by
    have hd : 1 ≤ p.length := by cases p <;> simp_all
    exact hd.trans_lt hp.length_lt
  have hM : volume G s c ≤ 2*n^2 :=
    (Finset.sum_le_sum_of_subset (Finset.subset_univ (zone G s))).trans hw
  have hδ : 0 < δ := by unfold δ; positivity
  have ha' : a+2+20 ≤ Nat.clog 2 n := by unfold n; omega
  have h := scaleCall_good hG p hp hne c hc hports hp.length_lt.le hM δ hδ
  have hs := h.weaken (fun _ hz => hz) (scale_price p (a+2) hn ha' _) le_rfl
  simp only [powerRate]
  rw [add_mul]
  refine Paid.Meets.weaken ?_ (fun _ hz => hz) le_rfl (four_errors n a hn)
  apply hs.seq (show 0 ≤ δ+(δ+δ) by positivity)
  rintro T ⟨ht,hl,hu,_⟩
  exact hnext T ht hl hu

/-- Joint accuracy and distance-sensitive power bound. This includes
adaptive component measurements in both passes and earlier retries.
Classical computation and synthesis of the walk itself are not priced. -/
theorem measured_good (hG : G.IsAcyclic) (p : G.Walk s t) (hp : p.IsPath) (hne : s ≠ t)
    (c : V → ℕ) (hc : ∀ v, 1 ≤ c v) (hports : ∀ v, ports G v ≤ c v)
    (hw : ∑ v, c v ≤ 2*(Fintype.card V)^2)
    (a : ℕ) (ha : a+22 ≤ Nat.clog 2 (Fintype.card V))
    (f : V ↪ Bits (Direction.width (Fintype.card V)))
    (e : CutPacking (Fintype.card V)) (g : TagPacking (Fintype.card V)) :
    let n := Fintype.card V
    Paid.Meets (measured p a c f e g) (· = p.support)
      (powerRate n * Real.sqrt ((p.length:ℝ)*volume G s c)) (1/(n:ℝ)^a) := by
  apply after_scale hG p hp hne c hc hports hw a ha (fun T => atScale p T (a+2) c f e g)
  exact fun T ht hl hu => atScale_good hG p hp hne T (a+2) ht hl hu (by omega) c hc hports hw f e g

end PathPrinting.Forest
