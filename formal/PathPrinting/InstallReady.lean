module

public import PathPrinting.InstallKit
public import PathPrinting.InstallPrice
public import PathPrinting.InstallBound
public import PathPrinting.PrintPrice
public import PathPrinting.PrintRoot
public import PathPrinting.LinearPrice
public import PathPrinting.RiskBranch

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Ten
open SimpleGraph GraphFlow Balls Slots

/-- Use the public upper bound as the multiplier. It dominates the
analytical sufficient value and has no graph-dependent real inputs. -/
def install (R : Rules) (g n draw run fee : ℕ) : Scheme :=
  let L := size n
  ⟨kit R g n L draw run,sensor g n L,R,L,(L:ℝ)^324*(1+(draw:ℝ)+run+fee),fee⟩

/-- Fixed electrical constants and public size conditions suffice for
the same program at every pair, in every graph of the given order. -/
structure Public (R : Rules) (g n : ℕ) (β α : ℝ) : Prop where
  positive : 0 < β
  unit : β ≤ 1
  power : 0 ≤ α
  fixed : R.Fixed
  dyadic : R.γ = (1/2:ℝ)^g
  gamma : R.γ ≤ β/(32+33*β)
  quota_eq : R.q = quota (rootDensity β) R.γ
  order : 0 < n
  exponent : α ≤ size n
  window : Window R g n (size n)
  room : Room n (size n) (1/256) R.reach R.γ (lightRate R.q R.D R.ξ)
  gap : 5*(1/(size n:ℝ)^32) ≤ lightRate R.q R.D R.ξ
  scale : 256*R.reach ≤ (size n:ℝ)^10
  confidence : α ≤ R.confidence
  slack : (R.confidence:ℝ)+810 ≤ size n
  slope_eq : R.batches = slope R R.confidence
  batches_le : R.batches ≤ size n

variable {R : Rules} {g n : ℕ} {β α M : ℝ}

theorem eventually_public_start (hb : 0 < β) (hu : β ≤ 1) (ha : 0 ≤ α) :
    ∃ (R : Rules) (g n₀ : ℕ), R.D₀ = startCutoff R.q R.γ ∧
      ∀ n ≥ n₀, Public R g n β α := by
  obtain ⟨hm,hm',_⟩ := root_density hb hu
  obtain ⟨R,g,hr,hg,hγ,hq,hd,hl⟩ := light_constants_start hb hm hm'
  let u := ⌈α⌉₊
  let b := slope R u
  let S := { R with confidence := u, batches := b }
  have hs : S.Fixed := hr.schedule u b
  obtain ⟨n₁,h₁⟩ := eventually_large (max ((u:ℝ)+810) b)
  obtain ⟨n₂,h₂⟩ := eventual_window hs.fit g
  obtain ⟨n₃,h₃⟩ := eventual_room (by norm_num : (0:ℝ) < 1/256) (by norm_num)
    (by linarith [hr.fit.reach] : 1 ≤ R.reach) hr.fit.gamma hl
  refine ⟨S,g,max n₁ (max n₂ n₃),hd,?_⟩
  intro n hn
  obtain ⟨h₁',h₂',h₃'⟩ : n₁ ≤ n ∧ n₂ ≤ n ∧ n₃ ≤ n := by simpa [max_le_iff] using hn
  obtain ⟨hp,ha'⟩ := h₁ n h₁'
  obtain ⟨ho,_,hgap,hscale⟩ := h₃ n h₃'
  obtain ⟨hu',hb'⟩ := max_le_iff.mp ha'
  have hα : α ≤ u := Nat.le_ceil _
  exact ⟨hb,hu,ha,hs,hg,hγ,hq,hp,by linarith,h₂ n h₂',ho,hgap,hscale,hα,hu',rfl,
    Nat.cast_le.mp hb'⟩

theorem eventually_public (hb : 0 < β) (hu : β ≤ 1) (ha : 0 ≤ α) :
    ∃ (R : Rules) (g n₀ : ℕ), ∀ n ≥ n₀, Public R g n β α := by
  obtain ⟨R,g,n₀,_,h⟩ := eventually_public_start hb hu ha
  exact ⟨R,g,n₀,h⟩

namespace Public
variable (h : Public R g n β α)
include h

theorem batch_bound : R.batches * size n ≤ size n ^ 6 := by
  rw [h.slope_eq]
  exact (linear_slack h.fixed.fit.quota_pos h.window.large h.window.count
    (h.slope_eq ▸ h.batches_le)).2.2

theorem batch_count (draw run fee : ℕ) :
    (install R g n draw run fee).A.b.count = R.batches * size n ∧
      R.batches * size n < R.batches * (2*Nat.clog 2 (2*n)) := by
  have hb : 0 < R.batches := by rw [h.slope_eq]; exact Nat.succ_pos _
  exact ⟨rfl,Nat.mul_lt_mul_of_pos_left (size_spec h.order).2 hb⟩

theorem funding (draw run fee : ℕ) :
    let C := install R g n draw run fee
    C.sufficient n ≤ C.B ∧ C.coefficient (1/256) n ≤ C.N^800*(1+(draw:ℝ)+run+fee) := by
  let C := install R g n draw run fee
  let T := 1+(draw:ℝ)+run+fee
  have hd0 : (0:ℝ) ≤ draw := by positivity
  have hu0 : (0:ℝ) ≤ run := by positivity
  have hf0 : (0:ℝ) ≤ fee := by positivity
  have ht : 1 ≤ T := by unfold T; linarith
  have hc : (C.A.b.count:ℝ) ≤ (size n:ℝ)^6 := by
    exact_mod_cast (show C.A.b.count ≤ size n ^ 6 from h.batch_bound)
  have hr : rate C.A.P ≤ (size n:ℝ)^250 := (h.window.precise h.fixed.fit le_rfl 1).2.2
  have hd : (draw:ℝ) ≤ T := by unfold T; linarith
  have hu : (run:ℝ) ≤ T := by unfold T; linarith
  have hf : 1+(fee:ℝ) ≤ T := by unfold T; linarith
  have hl := Scheme.light_bound (C := C) h.window.large ht h.window.ceiling h.window.levels
    hc (Nat.cast_pow _ _) hr hd hu hf
  obtain ⟨hloc,hord,hm⟩ := Scheme.factor_bounds (C := C) h.window.large h.window.reach
    h.fixed.fit.gamma h.room.log rfl
  have ho := h.window.overhead_bound h.fixed.fit
  have hb : C.sufficient n ≤ C.B :=
    Scheme.sufficient_bound (C := C) h.window.large ht h.window.length hc hl ho hloc
  exact ⟨hb,Scheme.coefficient_of_bound (C := C) h.window.large ht h.window.length hc hl ho
    ((C.sufficient_pos n h.room.size).le.trans hb) le_rfl hord hm⟩

/-- Arbitrary external tariffs cancel: they enlarge the invoice but also
the minimum charge for a true call. The confidence is fixed before them. -/
theorem risk (draw run fee : ℕ) {d : ℕ} {W : ℝ} (hd : d ≤ n) (hw : W ≤ 2*(n:ℝ)^2) :
    let C := install R g n draw run fee
    C.riskRate (localTarget R.confidence (size n)) * C.price (1/256) n d W ≤
      (n:ℝ)^(-α) := by
  let C := install R g n draw run fee
  let δ := localTarget R.confidence (size n)
  have hr : 0 ≤ C.riskRate δ := (div_pos (Real.exp_pos _) C.weight_pos).le
  have hc : C.coefficient (1/256) n ≤ (size n:ℝ)^800*C.weightFee :=
    (h.funding draw run fee).2
  have hu := linear_price (by exact_mod_cast h.order) (logs h.order).2.2.1
    h.window.large h.power h.confidence hd hw
  calc
    _ ≤ C.riskRate δ * ((size n:ℝ)^800*C.weightFee*Real.sqrt (d*W)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _)) hr
    _ = C.riskRate δ * C.weightFee * ((size n:ℝ)^800*Real.sqrt (d*W)) := by ring
    _ = δ * ((size n:ℝ)^800*Real.sqrt (d*W)) := by
      rw [Scheme.riskRate,div_mul_cancel₀ _ C.weight_pos.ne']
    _ ≤ _ := hu

theorem limit (draw run fee : ℕ) :
    let C := install R g n draw run fee
    0 ≤ C.B ∧ (C.depth:ℝ)*(C.light*C.localFactor n+C.heavy/C.N^14) ≤ C.B := by
  let C := install R g n draw run fee
  have hb := (h.funding draw run fee).1
  refine ⟨(C.sufficient_pos n h.room.size).le.trans hb,C.sufficient_limit n h.room.size hb ?_⟩
  have hh := (count_slack (by linarith [h.window.large]) h.fixed.fit.quota_pos
    h.window.count h.window.batch).2.2
  have hc : (↑(R.batches * size n):ℝ) ≤ (size n:ℝ)^6 := by exact_mod_cast h.batch_bound
  change 4*(Prefix.levels R n:ℝ)*↑(R.batches * size n) ≤ (size n:ℝ)^14
  apply le_trans _ hh
  have := h.window.length
  gcongr

theorem sound {V : Type} [Fintype V] {G : SimpleGraph V} {s t : V} {c : V → ℕ}
    {p : G.Walk s t} (hn : Fintype.card V = n) (hp : p.IsPath) (hd : DeletionCount p β)
    (hc : Capacity G c) (hw : OnePin.mass (cut G s (weight c)) ≤ M) (hm : M ≤ 2*(n:ℝ)^2)
    (draw run fee : ℕ) :
    (install R g n draw run fee).Sound p c β (rootDensity β) (1/256) M
      (localTarget R.confidence (size n)) := by
  obtain ⟨hm',hu,_⟩ := root_density h.positive h.unit
  have hl : (16:ℝ) ≤ size n := by linarith [h.window.large]
  obtain ⟨hb,ht⟩ := h.limit draw run fee
  have hbank := h.window.bank h.fixed.fit hm
  have hconf := target_local h.slack (Prefix.levels R n)
  refine ⟨hp,hd,h.positive,hm',hu,h.quota_eq,h.gamma,hn.le,hc,hw,Real.exp_pos _,
    h.window.fits h.fixed h.dyadic h.slack h.slope_eq h.batches_le hm draw run,
    {hbank with confidence := div_pos (Real.exp_pos _) (by norm_num)
                risk := fun i => (hbank.risk i).trans (by gcongr)},?_,?_,h.gap,
    (ordinary_precision hl h.fixed.fit.gamma h.window.scale).2.2,
    h.room.ordinary_scale h.scale,hb,?_⟩
  · rw [hn]; exact h.room
  · exact lt_of_lt_of_le (by norm_num : (1:ℝ) < 16) hl
  · rw [hn]; exact ht

end Public
end PathPrinting.Electrical.Ten
