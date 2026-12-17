module

public import PathPrinting.FirstInvoice
public import PathPrinting.LabelInvoice
public import PathPrinting.Survivors
public import PathPrinting.ComponentMeter

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.CutPlan

open SimpleGraph Hash Direction Schedule Finset
variable {V : Type} [Fintype V] {G : SimpleGraph V} {Q : CutPlan G} {r L : ℕ}

/-- Fixed parameters of the measured controller on a single pair of tapes.
The route field of Q is used only in the specification. -/
structure Meter (Q : CutPlan G) (r L : ℕ) where
  σ : Q.Seeds
  f : V ↪ Bits r
  c : V → ℕ
  τ : Fin L → Seed r
  δ : ℝ

namespace Meter
variable (D : Meter Q r L)

structure Ready : Prop where
  sound : Sound D.σ D.f D.c D.τ
  ports : ∀ v, Forest.ports G v ≤ D.c v
  total : ∑ v, D.c v ≤ 2*(Fintype.card V)^2
  positions : 0 < L
  risk : 0 < D.δ

/-- Clamp levels on malformed inputs. Round the diameter up to a power
of two and size the whole clock menu before requesting any readings.
With uniform slots the sum is just n times the known slot capacity. -/
def device (i : ℕ) (K : SimpleGraph V) (x : V) (P : Sym2 V → Bool) : Search K :=
  let b := Nat.clog 2 (Q.H (min i Q.m))
  ⟨x,D.c,b,componentIndex (Fintype.card V) b (∑ v, D.c v),P⟩

def gauge (i : ℕ) := D.device i G Q.source (fun _ => false)

def factor (i : ℕ) :=
  let A := D.gauge i
  A.coefficient (A.scanTrials D.δ) (A.freshDraws D.δ) +
    (r+1)*A.labelTrials Unit r D.δ*156 +
    (r+1)*A.labelTrials (Search.TagId r L) r D.δ*156

def peak := (range (Q.m+1)).sup D.factor
def rate : ℝ := D.peak * 64
def cap := (range (Q.m+1)).sup (fun i => D.factor i * tick (D.gauge i).K)

def unit (x : V) (i : ℕ) := D.rate * baseAt D.σ D.c x i

theorem rate_nonneg : 0 ≤ D.rate := by unfold rate; positivity
theorem unit_nonneg (x : V) (i : ℕ) : 0 ≤ D.unit x i :=
  mul_nonneg D.rate_nonneg (baseAt_nonneg _ _ _ _)

variable {D} {x : V} {i : ℕ}

theorem Ready.valid (h : D.Ready) (hx : x ∈ Q.route.support) (hi : i ≤ Q.m)
    (P : Sym2 V → Bool) : (D.device i (Q.graph D.σ x i) x P).Valid := by
  apply Q.anchor_calibrated D.σ h.sound.valid h.sound.root h.sound.safe x hx i hi _
    h.sound.positive h.total h.ports _ rfl
  simp only [device,Search.H,min_eq_left hi]
  exact Nat.le_pow_clog (by decide) _

private theorem radius (h : D.Ready) (hi : i ≤ Q.m) :
    2^Nat.clog 2 (Q.H (min i Q.m)) ≤ 4*Q.H i := by
  rw [min_eq_left hi]
  have h₂ : 1 < Q.H i := by
    have hn := Nat.pow_le_pow_left h.sound.valid.base 6
    have hh := Q.h_pos h.sound.valid i hi
    exact lt_of_lt_of_le (by decide : 1 < 2^6*1) (Nat.mul_le_mul hn hh)
  have he := Nat.succ_pred_eq_of_pos (Nat.clog_pos (by decide : 1 < 2) h₂)
  have hp := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) h₂
  conv_lhs => rw [← he,pow_succ]
  omega

private theorem local_rate (h : D.Ready) (hi : i ≤ Q.m)
    (P : Sym2 V → Bool) {m : ℕ} (hm : m ≤ D.factor i) :
    let A := D.device i (Q.graph D.σ x i) x P
    (m:ℝ) * 32 * Real.sqrt (A.H*A.volume) ≤ D.unit x i := by
  intro A
  have hvol := A.volume_zone Reachable.rfl
  rw [hvol]
  have hm' : (m:ℝ) ≤ D.peak :=
    Nat.cast_le.mpr (hm.trans (le_sup (f := D.factor) (mem_range.mpr (Nat.lt_succ_of_le hi))))
  let w := (∑ z ∈ zone (Q.graph D.σ x i) x, D.c z)
  have hr : (A.H:ℝ) ≤ 4*Q.H i := by exact_mod_cast radius h hi
  have hs : Real.sqrt ((A.H:ℝ)*w) ≤ 2*baseAt D.σ D.c x i := by
    unfold baseAt
    rw [← Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2),← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    exact (mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg w)).trans (le_of_eq (by
      change 4*(Q.H i:ℝ)*w = 2^2*((Q.H i:ℝ)*w)
      ring))
  calc
    _ ≤ (D.peak:ℝ)*32*(2*baseAt D.σ D.c x i) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hm' (by norm_num)) hs
        (Real.sqrt_nonneg _) (by positivity)
    _ = _ := by unfold unit rate; ring

theorem Ready.budgets (h : D.Ready) (x : V) (hi : i ≤ Q.m) (P : Sym2 V → Bool) :
    let A := D.device i (Q.graph D.σ x i) x P
    A.scanCost D.δ ≤ D.unit x i ∧
    A.labelBudget r (A.labelTrials Unit r D.δ) ≤ D.unit x i ∧
    A.labelBudget r (A.labelTrials (Search.TagId r L) r D.δ) ≤ D.unit x i := by
  intro A
  exact ⟨local_rate h hi P (m := A.coefficient (A.scanTrials D.δ) (A.freshDraws D.δ))
    ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)),
    local_rate h hi P (m := (r+1)*A.labelTrials Unit r D.δ*156)
      ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)),
    local_rate h hi P (m := (r+1)*A.labelTrials (Search.TagId r L) r D.δ*156)
      (Nat.le_add_left _ _)⟩

theorem limits (D : Meter Q r L) (i : ℕ) (K : SimpleGraph V) (x : V) (P : Sym2 V → Bool) :
    let A := D.device i K x P
    A.scanCap D.δ ≤ D.cap ∧ A.labelCap Unit r D.δ ≤ D.cap ∧
      A.labelCap (Search.TagId r L) r D.δ ≤ D.cap := by
  intro A
  let j := min i Q.m
  have hj : D.factor i * tick A.K ≤ D.cap := by
    have he : D.gauge j = D.gauge i := by simp [gauge,j,device]
    have hf : D.factor j = D.factor i := by simp only [factor,he]
    have h := le_sup (f := fun l => D.factor l * tick (D.gauge l).K)
      (mem_range.mpr (Nat.lt_succ_of_le (min_le_right i Q.m)))
    change D.factor j * tick (D.gauge j).K ≤ D.cap at h
    rw [hf,he] at h
    exact h
  have ha : A.coefficient (A.scanTrials D.δ) (A.freshDraws D.δ) ≤ D.factor i :=
    (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have hb : (r+1)*A.labelTrials Unit r D.δ*156 ≤ D.factor i :=
    (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have hc : (r+1)*A.labelTrials (Search.TagId r L) r D.δ*156 ≤ D.factor i :=
    Nat.le_add_left _ _
  exact ⟨(Nat.mul_le_mul_right _ ha).trans hj,
    by simpa only [Search.labelCap, Nat.mul_assoc] using (Nat.mul_le_mul_right _ hb).trans hj,
    by simpa only [Search.labelCap, Nat.mul_assoc] using (Nat.mul_le_mul_right _ hc).trans hj⟩

end Meter
end PathPrinting.Forest.CutPlan
