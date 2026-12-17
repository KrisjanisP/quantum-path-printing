module

public import PathPrinting.Probe
public import PathPrinting.FirstCost

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Terminal

open SimpleGraph Slots Schedule
open scoped PathPrinting.GraphFlow

variable {K : ℕ}

/-- Use the first accepted plus clock, and one fresh minus stream there.
The zero on failure has no accuracy guarantee. -/
def reading (e : Index K → ℝ) : ℝ :=
  ((first e (1/128)).map fun i => e (i,true)).getD 0

def powers (n : ℕ) (e : Index K → ℝ) : ℕ :=
  work 10 1 n ((first e (1/128)).getD (Fin.last K)).val

theorem powers_cap (n : ℕ) (e : Index K → ℝ) : powers n e ≤ n * (72 * tick K) := by
  let i := (first e (1/128)).getD (Fin.last K)
  have h : tick i ≤ tick K :=
    Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ (Nat.le_of_lt_succ i.isLt))
  exact (work_le 10 1 n i (by decide)).trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 72 h))

theorem local_read {e e' : Index K → ℝ} {i : Fin (K+1)}
    (hi : first e (1/128) = some i) (hp : ∀ j ≤ i, e' (j,false) = e (j,false))
    (hm : e' (i,true) = e (i,true)) (n : ℕ) :
    reading e' = reading e ∧ powers n e' = powers n e := by
  simp only [reading,powers,first_local _ _ _ i hi hp,hi,Option.map_some,
    Option.getD_some,hm,and_self]

variable {V D : Type} [Fintype V] [Fintype D] {G H : SimpleGraph V}

/-- The source-component indicator of G still has zero energy in H,
even when the filtered graph disconnects the terminals. No diameter
bound or distance estimate is used to choose the calibration clock. -/
theorem signal (L : Layout V Bool H.edgeSet D) (hHG : H ≤ G)
    (x : V) (c : V → ℝ) (h : ℝ) (n : ℕ) (e : Index K → ℝ)
    (hh : 1 ≤ h) (hc : ∀ v, 0 ≤ c v) (hv : L.Valid c h)
    (hor : GraphFlow.IsOrientation H L.G)
    (hx : G.Reachable x (L.pin true)) (hy : G.Reachable x (L.pin false))
    (hw : 1 ≤ OnePin.mass (cut G x c))
    (hcap : 256*h*OnePin.mass (cut G x c) ≤ (Calibration.clock K)^2)
    (ha : ∀ i, |e i - L.probeQ K h i| ≤ 1/512+1/512) :
    let W := OnePin.mass (cut G x c)
    (∃ i, first e (1/128) = some i) ∧
      (∀ F : H.edgeSet → ℝ, Flow.Electric L.G (L.pin true) (L.pin false) F →
        |reading e - h/(h+Flow.energy F)| < 1/24) ∧
      ((¬ H.Reachable (L.pin true) (L.pin false)) → |reading e| < 1/24) ∧
      (powers n e : ℝ) ≤ n * 2304 * Real.sqrt (h*W) := by
  classical
  intro W
  let f := cut G x (fun _ => (1:ℝ))
  have hpos : 0 < h := by linarith
  have hxf : f (L.pin true) = 1 := by simp [f,cut,hx]
  have hyf : f (L.pin false) = 1 := by simp [f,cut,hy]
  have he : PathEnergy.energy H f ≤ (1/64)/(4*h) := by
    have he0 : PathEnergy.energy G f = 0 := localEnergy_one G x
    exact (ClockReuse.energy_mono H G f hHG).trans (he0.le.trans (by positivity))
  have hm : OnePin.normSq c f = W := by
    simpa [f,W,OnePin.norm_one] using cut_norm G x c (fun _ => 1)
  have hmass (j : ℕ) (hj : 256*h*W ≤ (Calibration.clock j)^2) :
      4*h*OnePin.normSq c f ≤ (1/64)*(Calibration.clock j)^2 := by
    rw [hm]; linarith
  have hacc : ∀ i, |e i - L.probeQ K h i| ≤ (1/64)/4 :=
    fun i => (ha i).trans (by norm_num)
  obtain ⟨i,hi,_,hF,hnot,_⟩ := L.probe_success K 10 c f h (1/64) e hpos
    (by norm_num) hc hv hor hxf hyf he (hmass K hcap) hacc
  norm_num at hi
  have hstop (j : Fin (K+1)) (hj : 256*h*W ≤ (Calibration.clock j)^2) :
      e (j,false) ≤ 1/128 := by
    have hplus := L.profile_quarter c f h (Calibration.clock j) (1/64) hpos
      (Calibration.clock_ge_two j) hc hv hor hxf hyf (by norm_num) he (hmass j hj)
    have hu := (abs_le.mp (ha (j,false))).2
    simp only [Layout.probeQ,probeSign, Bool.false_eq_true, ite_false] at hu
    linarith
  refine ⟨⟨i,hi⟩,?_,?_,?_⟩
  · intro F hflow
    simp only [reading,hi,Option.map_some,Option.getD_some]
    exact lt_of_le_of_lt (hF F hflow) (by norm_num)
  · intro hn
    simp only [reading,hi,Option.map_some,Option.getD_some]
    exact lt_of_le_of_lt (hnot hn) (by norm_num)
  · simp only [powers,hi,Option.getD_some]
    have hM : 1 ≤ 256*h*W :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hh) hw
    apply (first_cost e _ i hi _ hM hstop 10 n).trans
    rw [mul_assoc (256:ℝ),Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 256),
      show Real.sqrt 256 = 16 by
        rw [show (256:ℝ) = 16^2 by norm_num,Real.sqrt_sq (by norm_num)]]
    norm_num
    exact le_of_eq (by ring)

end PathPrinting.Forest.Terminal
