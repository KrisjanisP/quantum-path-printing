module

public import PathPrinting.BallClockBound
public import PathPrinting.BallControlBound
public import PathPrinting.BallRadialBound
public import PathPrinting.BallRetryBound
public import PathPrinting.BallScaleBound
public import PathPrinting.BallRateBound

@[expose] public section
noncomputable section
namespace PathPrinting.Balls

variable {P : Settings} {b A N : ℕ} {α δ M : ℝ}

/-- Every field here is bounded for the same selected schedule. -/
structure Settings.Sized (P : Settings) (b A : ℕ) (α : ℝ) (N : ℕ) (δ : ℝ) : Prop where
  levels : (size N A α δ).Cost P.levels 4
  bits : (size N A α δ).Cost P.bits 40
  clocks : (size N A α δ).Cost P.clocks 48
  draws : (size N A α δ).Cost P.draws 40
  shots : (size N A α δ).Cost P.shots 150
  depth : (size N A α δ).Cost (P.heightCap N) 20
  calls : (size N A α δ).Cost (P.calls b A α) 55
  retries : (size N A α δ).Cost (P.repetitions b A α N δ) 90
  coefficient : (size N A α δ).Cost (P.coefficient b α N) 400
  price : (size N A α δ).Cost (P.slotRate b A α N δ) 550
  dyadic : threshold b A α < 2*P.γ

theorem Settings.Planned.sized (h : P.Planned b α N M (nodeBudget A α N (δ/2)))
    (hb : 1 ≤ b) (hA : b ≤ A) (ha : 0 < α) (ha' : α ≤ 1) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hm : M ≤ 4*(N:ℝ)^2) (hg : threshold b A α < 2*P.γ) :
    P.Sized b A α N δ := by
  let X := size N A α δ
  obtain ⟨hsize,hinv,hn,hl⟩ := size_inputs N A ha hd hd'
  have hlog := Base.log_size hn
  have hfloor : X.Cost (Nat.log 2 N) 1 := hn.mono (by positivity)
    (by exact_mod_cast (Nat.log_le_clog 2 N).trans (Nat.clog_mono_right 2 (Nat.le_succ N)))
  have hmax := Base.maxDepth_bound hsize hinv hlog
  have hh : X.Cost (P.heightCap N) 20 :=
    hmax.mono (by positivity) (by exact_mod_cast depth_le hb hA ha ha' hg N)
  have hnode := Base.nodeBudget_bound hd hl hmax hlog
  have hpos : 0 < nodeBudget A α N (δ/2) := by unfold nodeBudget; positivity
  have hγ := Base.gamma_bound hb hA ha ha' hg hsize hinv
  have hr := Base.radial_bound hb hA ha ha' hsize hinv
  have hu := Base.radius_bound hγ hr
  have ht : X.Cost P.θ⁻¹ 32 := by rw [h.margin]; exact Base.margin_bound ha P.pos hinv hγ
  obtain ⟨hL,hB,hK⟩ := Base.clock_bound h hm hn ht hu
  have hD := Base.draws_bound h hγ hpos hnode
  have hS := Base.shots_bound h hpos hnode ht (Base.testCount_bound hL hK hD)
  have hC := Base.calls_bound hsize hr hD
  have hR := Base.repetitions_bound hC hh hd hl hlog
  have hf := Base.coefficient_bound hγ ht hu hL hB hD hS hh hfloor
  exact ⟨hL,hB,hK,hD,hS,hh,hC,hR,hf,Base.slotRate_bound hf hC hR,hg⟩

end PathPrinting.Balls
