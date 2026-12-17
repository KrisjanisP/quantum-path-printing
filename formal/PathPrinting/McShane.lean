module

public import PathPrinting.Flow
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Finset.Max

@[expose] public section

noncomputable section
namespace PathPrinting.Flow

variable {V : Type*}

def PseudoSq (B : V → V → ℝ) : Prop :=
  (∀ x y, 0 ≤ B x y) ∧ (∀ x, B x x = 0) ∧
  (∀ x y, B x y = B y x) ∧
  ∀ x y z, Real.sqrt (B x z) ≤ Real.sqrt (B x y) + Real.sqrt (B y z)

lemma PseudoSq.zero : PseudoSq (fun _ _ : V => 0) := by
  simp [PseudoSq]

lemma PseudoSq.drop (p : V → ℝ) : PseudoSq (fun x y => (p x - p y)^2) := by
  refine ⟨fun _ _ => sq_nonneg _, fun _ => by simp, ?_, ?_⟩
  · intro x y; ring
  · intro x y z
    simp only [Real.sqrt_sq_eq_abs]
    have := abs_add_le (p x - p y) (p y - p z)
    convert this using 1; congr 1; ring

private lemma sqrt_add_triangle {a b c d e f : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f)
    (h₁ : Real.sqrt a ≤ Real.sqrt b + Real.sqrt c)
    (h₂ : Real.sqrt d ≤ Real.sqrt e + Real.sqrt f) :
    Real.sqrt (a+d) ≤ Real.sqrt (b+e) + Real.sqrt (c+f) := by
  have hcross : Real.sqrt b * Real.sqrt c + Real.sqrt e * Real.sqrt f ≤
      Real.sqrt (b+e) * Real.sqrt (c+f) := by
    have hb' := Real.sq_sqrt hb
    have hc' := Real.sq_sqrt hc
    have he' := Real.sq_sqrt he
    have hf' := Real.sq_sqrt hf
    have hbe := Real.sq_sqrt (add_nonneg hb he)
    have hcf := Real.sq_sqrt (add_nonneg hc hf)
    have hdet := sq_nonneg (Real.sqrt b * Real.sqrt f - Real.sqrt e * Real.sqrt c)
    have hnon : 0 ≤ Real.sqrt (b+e) * Real.sqrt (c+f) := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hnon' : 0 ≤ Real.sqrt b * Real.sqrt c + Real.sqrt e * Real.sqrt f := by positivity
    nlinarith [sq_nonneg (Real.sqrt b * Real.sqrt c + Real.sqrt e * Real.sqrt f),
      sq_nonneg (Real.sqrt (b+e) * Real.sqrt (c+f))]
  have := Real.sq_sqrt ha
  have := Real.sq_sqrt hb
  have := Real.sq_sqrt hc
  have := Real.sq_sqrt hd
  have := Real.sq_sqrt he
  have := Real.sq_sqrt hf
  have := Real.sq_sqrt (add_nonneg ha hd)
  have := Real.sq_sqrt (add_nonneg hb he)
  have := Real.sq_sqrt (add_nonneg hc hf)
  have := Real.sqrt_nonneg a
  have := Real.sqrt_nonneg b
  have := Real.sqrt_nonneg c
  have := Real.sqrt_nonneg d
  have := Real.sqrt_nonneg e
  have := Real.sqrt_nonneg f
  have := Real.sqrt_nonneg (a+d)
  have := Real.sqrt_nonneg (b+e)
  have := Real.sqrt_nonneg (c+f)
  nlinarith [sq_nonneg (Real.sqrt b + Real.sqrt c - Real.sqrt a),
    sq_nonneg (Real.sqrt e + Real.sqrt f - Real.sqrt d)]

lemma PseudoSq.add {B C : V → V → ℝ} (hb : PseudoSq B) (hc : PseudoSq C) :
    PseudoSq (fun x y => B x y + C x y) := by
  refine ⟨fun x y => add_nonneg (hb.1 x y) (hc.1 x y), ?_, ?_, ?_⟩
  · intro x; simp [hb.2.1 x, hc.2.1 x]
  · intro x y; simp only; rw [hb.2.2.1 x y, hc.2.2.1 x y]
  · intro x y z
    exact sqrt_add_triangle (hb.1 x z) (hb.1 x y) (hb.1 y z)
      (hc.1 x z) (hc.1 x y) (hc.1 y z) (hb.2.2.2 x y z) (hc.2.2.2 x y z)

lemma PseudoSq.scale {B : V → V → ℝ} (hb : PseudoSq B) (a : ℝ) (ha : 0 ≤ a) :
    PseudoSq (fun x y => a * B x y) := by
  refine ⟨fun x y => mul_nonneg ha (hb.1 x y), ?_, ?_, ?_⟩
  · intro x; simp [hb.2.1 x]
  · intro x y; simp only; rw [hb.2.2.1 x y]
  · intro x y z
    simp only [Real.sqrt_mul ha]
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (hb.2.2.2 x y z) (Real.sqrt_nonneg _)

theorem PseudoSq.extend [Fintype V] {B : V → V → ℝ} (hb : PseudoSq B)
    (S : Set V) (hs : S.Nonempty) (p : V → ℝ)
    (hp : ∀ x ∈ S, ∀ y ∈ S, (p x-p y)^2 ≤ B x y) :
    ∃ f : V → ℝ, (∀ x ∈ S, f x = p x) ∧ ∀ x y, (f x-f y)^2 ≤ B x y := by
  classical
  let t : Finset V := S.toFinset
  have ht : t.Nonempty := by simpa [t] using hs
  let q (x : V) : Finset ℝ := t.image (fun s => p s + Real.sqrt (B x s))
  have hq (x : V) : (q x).Nonempty := ht.image _
  let f (x : V) := (q x).min' (hq x)
  have upper (x s : V) (h : s ∈ S) : f x ≤ p s + Real.sqrt (B x s) := by
    apply Finset.min'_le
    exact Finset.mem_image.mpr ⟨s, by simpa [t] using h, rfl⟩
  have lower (x : V) (a : ℝ) (h : ∀ s ∈ S, a ≤ p s + Real.sqrt (B x s)) : a ≤ f x := by
    apply Finset.le_min'
    intro b hb'
    obtain ⟨s, hs', rfl⟩ := Finset.mem_image.mp hb'
    exact h s (by simpa [t] using hs')
  have hbound (x y : V) (hx : x ∈ S) (hy : y ∈ S) :
      p x - p y ≤ Real.sqrt (B x y) := by
    have h := hp x hx y hy
    have hsqrt := Real.sq_sqrt (hb.1 x y)
    have hn := Real.sqrt_nonneg (B x y)
    nlinarith [sq_nonneg (p x - p y + Real.sqrt (B x y))]
  have heq : ∀ x ∈ S, f x = p x := by
    intro x hx
    apply le_antisymm
    · simpa [hb.2.1 x] using upper x x hx
    · apply lower
      intro s hs'
      linarith [hbound x s hx hs']
  have hlip (x y : V) : f x ≤ f y + Real.sqrt (B x y) := by
    have h : f x - Real.sqrt (B x y) ≤ f y := by
      apply lower
      intro s hs'
      have htri := hb.2.2.2 x y s
      have hu := upper x s hs'
      linarith
    linarith
  refine ⟨f, heq, ?_⟩
  intro x y
  have hxy := hlip x y
  have hyx := hlip y x
  rw [hb.2.2.1 y x] at hyx
  have hsqrt := Real.sq_sqrt (hb.1 x y)
  have hn := Real.sqrt_nonneg (B x y)
  nlinarith [sq_nonneg (Real.sqrt (B x y) - (f x-f y)),
    sq_nonneg (Real.sqrt (B x y) + (f x-f y))]

end PathPrinting.Flow
