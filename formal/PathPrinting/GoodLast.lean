module

public import PathPrinting.GoodLoop
public import PathPrinting.EndWrong

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph GraphFlow Flow Confidence

/-- Only the first four parameters affect a single bracket test. The
radius and loss threshold are proof parameters. The two integer schedule
fields are set after the geometric constants, before the graph size. -/
structure Rules where
  q : ℝ
  γ : ℝ
  D₀ : ℝ
  B₀ : ℝ
  D : ℝ
  ξ : ℝ
  confidence : ℕ := 0
  batches : ℕ := 1

namespace Rules
variable (R : Rules)

def a := R.γ^2/2^14
def b := turn R.q*R.a/128
def d := R.b*R.γ/(2*R.D₀)
def rate := rejectRate R.γ R.d
def finalLoss (err τ : ℝ) := 2*(2048*(R.ξ+err*R.D)/(R.γ*R.b)+τ)

structure Fit : Prop where
  pos : 0 < turn R.q
  small : turn R.q ≤ 1/16
  gamma : 0 < R.γ
  unit : R.γ ≤ 1
  start : 100 ≤ turn R.q/128*R.D₀
  wide : 128 ≤ R.b*R.B₀
  radius : 2*R.D₀/R.γ ≤ R.D
  loss : 0 < R.ξ
  local_gap : R.ξ ≤ R.b/100
  product : R.ξ*R.B₀*(8*(16*(R.D*R.B₀)/R.γ)+R.D*R.B₀) ≤ 1

variable {R : Rules}
namespace Fit
variable (h : R.Fit)
include h

theorem cutoff : 2 ≤ R.D₀ := by nlinarith [h.start,h.pos,h.small]

theorem band : 0 < R.b := by
  have := h.pos
  have := h.gamma
  unfold b a
  positivity

theorem distance : 0 < R.D := by
  have := h.gamma
  have hp : 0 < R.D₀ := by linarith [h.cutoff]
  exact lt_of_lt_of_le (by positivity) h.radius

theorem stop_size {n hat B : ℝ} (hb : 0 ≤ B)
    (hn : R.γ*n ≤ 2*hat) (hs : hat ≤ R.D₀*B) : n ≤ R.D*B := by
  apply le_trans _ (mul_le_mul_of_nonneg_right h.radius hb)
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ h.gamma).mpr
  linarith

theorem finalLoss_nonneg {err τ : ℝ} (he : 0 ≤ err) (ht : 0 ≤ τ) : 0 ≤ R.finalLoss err τ := by
  have := h.gamma
  have := h.loss
  have := h.band
  have := h.distance
  unfold finalLoss
  positivity

end Fit
end Rules

variable {V S : Type} [Fintype V] {G : SimpleGraph V} {x y a b : V} {R : Rules}
  {p : G.Walk x y} {l : G.Walk a b} {i j : ℕ} {N : Net V G.edgeSet}
  {e : G.edgeSet} {B M ε η τ : ℝ}

/-- The final pair encloses the *directed* step. For small B the
local deficit will be used instead of the large bypass bound. -/
def Ready (p : G.Walk x y) (i : ℕ) (R : Rules) (B : ℝ) : Option (V × V) → Prop
  | none => False
  | some s => ∃ (l : G.Walk s.1 s.2) (j : ℕ),
      l.IsSubwalk p ∧ AtStep l j (p.getVert i) (p.getVert (i+1)) ∧
      ((B < R.B₀ ∧ (l.length:ℝ) ≤ R.D*B) ∨ (l.length:ℝ) ≤ R.γ*B/8192)

omit [Fintype V] in
theorem Tracks.skip {hat : ℝ} (h : Tracks p i B R.q l j) (hf : R.Fit)
    (hb : 0 ≤ B) (hn : R.γ*l.length ≤ 2*hat) (hs : hat ≤ R.D₀*B)
    (ht : ¬ (R.B₀ ≤ B ∧ R.a*B ≤ hat)) :
    Ready p i R B (some (a,b)) := by
  refine ⟨l,j,h.1,h.2.1,?_⟩
  by_cases h0 : R.B₀ ≤ B
  · have hh := lt_of_not_ge (fun ha => ht ⟨h0,ha⟩)
    exact Or.inr (skip_or_jump hf.gamma hf.unit (hf.small.trans (by norm_num)) hb
      (Or.inr (by unfold Rules.a at hh; linarith)))
  exact Or.inl ⟨lt_of_not_ge h0,hf.stop_size hb hn hs⟩

theorem Sight.finish (A : Sight l N S R.q R.γ ε η τ)
    (h : Tracks p i B R.q l j) (hpr : Protected p N e R.D B R.ξ R.q M i)
    (hp : p.length = G.dist x y) (hf : R.Fit) (hb : 0 < B) (he : 0 ≤ ε+η)
    (hz : A.aimed j) (hw : A.w = R.b*B) (hlen : (l.length:ℝ) ≤ R.D*B) :
    miss A.law (Ready p i R B) ≤ R.finalLoss (ε+η) τ := by
  have hd := hpr.loss hp h.1 h.2.1 hlen A.bracket.electric
  have hl : (l.length:ℝ)-energy A.F ≤ A.w/100 := by
    rw [hw]
    linarith [mul_le_mul_of_nonneg_right hf.local_gap hb.le]
  apply le_trans _ ((A.narrow h hf.pos hf.small hz hl).trans ?_)
  · apply miss_mono
    rintro _ ⟨⟨u,v⟩,huv,rfl⟩
    obtain ⟨q,hq,_,hs,hs'⟩ := Narrow.segment huv A.bracket.shortest
    obtain ⟨k,hk,h1,h2,_⟩ := hs' j h.2.1.1.le hz
    refine ⟨q,k,hq.trans h.1,⟨hk,h1.trans h.2.1.2.1,h2.trans h.2.1.2.2⟩,Or.inr ?_⟩
    apply skip_or_jump hf.gamma hf.unit (hf.small.trans (by norm_num)) hb.le
    left
    rw [hw,← mul_assoc] at hs
    exact hs
  · have hg := hf.gamma
    have hband := hf.band
    have hd' : (l.length:ℝ)-energy A.F+(ε+η)*l.length ≤
        (R.ξ+(ε+η)*R.D)*B := by linarith [mul_le_mul_of_nonneg_left hlen he]
    have hh : lossRate R.γ A.w l.length (energy A.F) (ε+η) ≤
        2048*(R.ξ+(ε+η)*R.D)/(R.γ*R.b) := by
      unfold lossRate
      rw [hw,← mul_assoc,← div_div]
      apply (div_le_iff₀ hb).mpr
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    unfold risk jumpRisk Rules.finalLoss
    linarith only [hh,A.exhaust]

end PathPrinting.Electrical
