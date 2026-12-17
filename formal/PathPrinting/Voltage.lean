module

public import PathPrinting.Flow

@[expose] public section

noncomputable section
namespace PathPrinting.Flow
open scoped BigOperators
variable {V E : Type*} [Fintype E]

def cutoff (p : V → ℝ) (t : ℝ) (v : V) : ℝ :=
  if p v ≥ t then 1 else 0

omit [Fintype E] in
lemma cutoff_nonneg {G : Net V E} {f : E → ℝ} {p : V → ℝ} {t : ℝ}
    (h : ∀ i, f i = 0 ∨ f i = grad G p i) (i : E) :
    0 ≤ f i * grad G (cutoff p t) i := by
  classical
  rcases h i with hi | hi
  · simp [hi]
  · rw [hi]
    simp only [grad, cutoff]
    split_ifs <;> linarith

lemma cutoff_sum_nonneg {G : Net V E} {f : E → ℝ} {p : V → ℝ} {t : ℝ}
    (h : ∀ i, f i = 0 ∨ f i = grad G p i) :
    0 ≤ ∑ i, f i * grad G (cutoff p t) i :=
  Finset.sum_nonneg fun i _ => cutoff_nonneg h i

lemma current_abs_le_one {G : Net V E} {x y : V} {f : E → ℝ} {p : V → ℝ}
    (hf : UnitFlow G x y f) (h : ∀ i, f i = 0 ∨ f i = grad G p i) (i : E) :
    |f i| ≤ 1 := by
  classical
  rcases h i with hi | hi
  · simp [hi]
  · by_cases hp : p (G.head i) ≤ p (G.tail i)
    · let t := p (G.tail i)
      by_cases he : p (G.head i) = t
      · have : f i = 0 := by rw [hi]; simp [grad, t] at he ⊢; linarith
        simp [this]
      · have hh : p (G.head i) < t := lt_of_le_of_ne hp he
        have hs := Finset.single_le_sum (fun j _ => cutoff_nonneg (t := t) h j) (Finset.mem_univ i)
        have hu := hf (cutoff p t)
        have hu_le : cutoff p t x - cutoff p t y ≤ 1 := by
          simp only [cutoff]; split_ifs <;> norm_num
        have ht : grad G (cutoff p t) i = 1 := by simp [grad, cutoff, t, not_le.mpr hh]
        rw [ht, mul_one, hu] at hs
        have hfi : 0 ≤ f i := by rw [hi]; simp only [grad]; linarith
        rw [abs_of_nonneg hfi]; linarith
    · have hp' : p (G.tail i) < p (G.head i) := lt_of_not_ge hp
      let t := p (G.head i)
      have hs := Finset.single_le_sum (fun j _ => cutoff_nonneg (t := t) h j) (Finset.mem_univ i)
      have hu := hf (cutoff p t)
      have hu_le : cutoff p t x - cutoff p t y ≤ 1 := by
        simp only [cutoff]; split_ifs <;> norm_num
      have ht : grad G (cutoff p t) i = -1 := by simp [grad, cutoff, t, not_le.mpr hp']
      rw [ht, mul_neg_one, hu] at hs
      have hfi : f i ≤ 0 := by rw [hi]; simp only [grad]; linarith
      rw [abs_of_nonpos hfi]; linarith

lemma potential_diff_eq_energy {G : Net V E} {x y : V} {f : E → ℝ} {p : V → ℝ}
    (hf : UnitFlow G x y f) (h : ∀ i, f i = 0 ∨ f i = grad G p i) :
    p x - p y = energy f := by
  rw [← hf p]
  unfold energy
  apply Finset.sum_congr rfl
  intro i _
  rcases h i with hi | hi <;> simp [hi, pow_two]

lemma cutoff_positive_of_flow {G : Net V E} {f g : E → ℝ} {p : V → ℝ} {t : ℝ}
    (h : ∀ i, f i = 0 ∨ f i = grad G p i)
    (hg : ∀ i, g i ≠ 0 → f i = grad G p i)
    (hs : (∑ i, g i * grad G (cutoff p t) i) ≠ 0) :
    0 < ∑ i, f i * grad G (cutoff p t) i := by
  classical
  have hn := cutoff_sum_nonneg (t := t) h
  apply lt_of_le_of_ne hn
  intro hz
  apply hs
  apply Finset.sum_eq_zero
  intro i _
  have hi := Finset.single_le_sum (fun j _ => cutoff_nonneg (t := t) h j) (Finset.mem_univ i)
  rw [← hz] at hi
  by_cases gi : g i = 0
  · simp [gi]
  · have eq := hg i gi
    rw [eq] at hi
    simp only [grad, cutoff] at hi ⊢
    split_ifs at hi ⊢ <;> norm_num at hi ⊢ <;> linarith

lemma cutoff_separates {G : Net V E} {x y a b : V} {f g : E → ℝ} {p : V → ℝ} {t : ℝ}
    (hf : UnitFlow G x y f) (hg : UnitFlow G a b g)
    (h : ∀ i, f i = 0 ∨ f i = grad G p i)
    (hfg : ∀ i, g i ≠ 0 → f i = grad G p i)
    (ha : t ≤ p a) (hb : p b < t) : t ≤ p x ∧ p y < t := by
  classical
  have hs : (∑ i, g i * grad G (cutoff p t) i) ≠ 0 := by
    rw [hg]
    simp [cutoff, ha, not_le.mpr hb]
  have hp := cutoff_positive_of_flow h hfg hs
  rw [hf] at hp
  simp only [cutoff] at hp
  split_ifs at hp with hx hy <;> norm_num at hp
  exact ⟨hx, lt_of_not_ge hy⟩

lemma potential_order {G : Net V E} {x y a b : V} {f g : E → ℝ} {p : V → ℝ}
    (hf : UnitFlow G x y f) (hg : UnitFlow G a b g)
    (h : ∀ i, f i = 0 ∨ f i = grad G p i)
    (hfg : ∀ i, g i ≠ 0 → f i = grad G p i)
    (hab : p b < p a) : p a ≤ p x ∧ p y ≤ p b := by
  have hx := cutoff_separates hf hg h hfg (le_refl (p a)) hab
  refine ⟨hx.1, ?_⟩
  by_contra hn
  have hy : p b < p y := lt_of_not_ge hn
  let t := min (p a) ((p b + p y) / 2)
  have ha : t ≤ p a := min_le_left _ _
  have hb : p b < t := lt_min hab (by linarith)
  have hh := cutoff_separates hf hg h hfg ha hb
  have ht : t ≤ (p b + p y) / 2 := min_le_right _ _
  linarith

lemma potential_abs_le {G : Net V E} {x y a b : V} {f g : E → ℝ} {p : V → ℝ}
    (hf : UnitFlow G x y f) (hg : UnitFlow G a b g)
    (h : ∀ i, f i = 0 ∨ f i = grad G p i)
    (hfg : ∀ i, g i ≠ 0 → f i = grad G p i) :
    |p a - p b| ≤ p x - p y := by
  by_cases hab : p b < p a
  · have ho := potential_order hf hg h hfg hab
    rw [abs_of_nonneg (by linarith)]; linarith
  · by_cases hba : p a < p b
    · have hgn : UnitFlow G b a (fun i => -g i) := by
        intro q
        simp only [neg_mul, Finset.sum_neg_distrib, hg q]
        ring
      have hfg' : ∀ i, -g i ≠ 0 → f i = grad G p i := by
        intro i hi
        apply hfg i
        simpa using hi
      have ho := potential_order hf hgn h hfg' hba
      rw [abs_of_nonpos (by linarith)]; linarith
    · have hp := potential_diff_eq_energy hf h
      have he := energy_nonneg f
      have : p a = p b := by linarith
      simp [this, hp, he]

lemma electric_current_abs_le_one {G : Net V E} {x y : V} {f : E → ℝ}
    (hf : Electric G x y f) (i : E) : |f i| ≤ 1 := by
  obtain ⟨p, hp⟩ := hf.2
  exact current_abs_le_one hf.1 (fun i => Or.inr (congrFun hp i)) i

lemma electric_potential_abs_le {G : Net V E} {x y a b : V} {f g : E → ℝ} {p : V → ℝ}
    (hf : UnitFlow G x y f) (hp : f = grad G p) (hg : UnitFlow G a b g) :
    |p a - p b| ≤ energy f := by
  have h : ∀ i, f i = 0 ∨ f i = grad G p i := fun i => Or.inr (congrFun hp i)
  rw [← potential_diff_eq_energy hf h]
  exact potential_abs_le hf hg h (fun i _ => congrFun hp i)

lemma electric_potential_lower {G : Net V E} {x y v : V} {f g : E → ℝ} {p : V → ℝ}
    (hf : UnitFlow G x y f) (hp : f = grad G p) (hg : UnitFlow G x v g) :
    p y ≤ p v := by
  have h : ∀ i, f i = 0 ∨ f i = grad G p i := fun i => Or.inr (congrFun hp i)
  have he := energy_nonneg f
  have hxy := potential_diff_eq_energy hf h
  by_cases hv : p v < p x
  · exact (potential_order hf hg h (fun i _ => congrFun hp i) hv).2
  · linarith

lemma electric_coordinate {G : Net V E} {x y v : V} {f g h : E → ℝ} {p : V → ℝ}
    (hf : Electric G x y f) (hp : f = grad G p)
    (hg : Electric G x v g) (hh : Electric G y v h) :
    2 * (p x - p v) = energy f + energy g - energy h := by
  have hd : Electric G y v (fun i => g i - f i) := by
    constructor
    · intro q
      simp only [sub_mul, Finset.sum_sub_distrib, hg.1 q, hf.1 q]
      ring
    · obtain ⟨q, hq⟩ := hg.2
      refine ⟨fun z => q z - p z, ?_⟩
      funext i
      rw [hq, hp]
      simp only [grad]
      ring
  have heq : energy h = energy (fun i => g i - f i) := by
    have h1 := residual_identity hd hh.1
    have h2 := residual_identity hh hd.1
    have hn1 := energy_nonneg (fun i => h i - (g i - f i))
    have hn2 := energy_nonneg (fun i => (g i - f i) - h i)
    linarith
  have hcross : ∑ i, g i * f i = p x - p v := by
    rw [hp]
    exact hg.1 p
  have hexpand : energy (fun i => g i - f i) = energy g + energy f - 2 * (∑ i, g i * f i) := by
    unfold energy
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hexpand, hcross] at heq
  linarith

lemma electric_energy_triangle {G : Net V E} {x y v : V} {f g h : E → ℝ}
    (hf : Electric G x y f) (hg : Electric G x v g) (hh : Electric G y v h) :
    energy f ≤ energy g + energy h := by
  obtain ⟨q, hq⟩ := hg.2
  have hrev : Electric G v y (fun i => -h i) := by
    constructor
    · intro r
      simp only [neg_mul, Finset.sum_neg_distrib, hh.1 r]
      ring
    · obtain ⟨r, hr⟩ := hh.2
      refine ⟨fun z => -r z, ?_⟩
      funext i
      rw [hr]
      simp only [grad]
      ring
  have hen : energy (fun i => -h i) = energy h := by
    simp [energy]
  have hc := electric_coordinate hg hq hf hrev
  rw [hen] at hc
  have hl := electric_potential_lower hg.1 hq hf.1
  have he := potential_diff_eq_energy hg.1 (fun i => Or.inr (congrFun hq i))
  linarith
