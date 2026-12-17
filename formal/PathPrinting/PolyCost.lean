module

public import PathPrinting.FeePower
public import PathPrinting.LogPower
public import PathPrinting.RunBound
public import PathPrinting.FirstScale

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

open SimpleGraph Hash Direction CutPlan

/-- A deliberately loose coefficient for unit-cost control transitions
and component allowances. A component unit at level i has weight
sqrt(H_i times the volume of its actual queried component). -/
def passRate (n : ℕ) : ℝ := 8000000000000 * (4*(Nat.clog 2 n : ℝ))^65

private theorem pass_arith {n N m T d W steps : ℕ}
    (hn : 1 ≤ N) (hn' : N ≤ 4*Nat.clog 2 n) (hm : m+1 ≤ 5*N)
    (ht : T ≤ 8*d) (hd : 1 ≤ d) (hw : d ≤ W) (hs : steps ≤ 2*(N^12*T)) :
    (steps+1:ℕ) + (1000000000000:ℝ) * (N:ℝ)^58 * Real.sqrt (↑(N^12*T:ℕ)) *
        Real.sqrt (((m+1:ℕ):ℝ)*W) ≤ passRate n * Real.sqrt ((d:ℝ)*W) := by
  let x : ℝ := N
  have hx : 1 ≤ x := by dsimp [x]; exact_mod_cast hn
  have hx' : x ≤ 4*(Nat.clog 2 n : ℝ) := by dsimp [x]; exact_mod_cast hn'
  have h0 : 0 ≤ x := by linarith
  have hp : (d:ℝ) ≤ Real.sqrt ((d:ℝ)*W) := by
    have h : (d:ℝ)^2 ≤ (d:ℝ)*W := by
      rw [sq]; exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hw) (Nat.cast_nonneg _)
    simpa only [Real.sqrt_sq (Nat.cast_nonneg d)] using Real.sqrt_le_sqrt h
  have h1 : (steps + 1:ℕ) ≤ 17*N^12*d := by
    have h := Nat.mul_le_mul_left (N^12) ht
    have he := Nat.mul_pos (Nat.pow_pos hn (n := 12)) hd
    nlinarith
  have hs' : ((steps + 1:ℕ):ℝ) ≤ 17*x^65*Real.sqrt ((d:ℝ)*W) := by
    apply (Nat.cast_le (α := ℝ) |>.mpr h1).trans
    simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by decide : 12 ≤ 65))
      (by norm_num)) hp (by positivity) (by positivity)
  have hrad : (N^12*T)*((m+1)*W) ≤ (7*N^7)^2 * (d*W) := by
    calc
      _ ≤ (N^12*(8*d))*((5*N)*W) := by gcongr
      _ = 40*N^13*(d*W) := by ring
      _ ≤ 49*N^14*(d*W) := Nat.mul_le_mul_right _
        (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right hn (by decide)))
      _ = _ := by ring
  have hr : Real.sqrt (↑(N^12*T:ℕ)) * Real.sqrt (((m+1:ℕ):ℝ)*W) ≤
      7*x^7*Real.sqrt ((d:ℝ)*W) := by
    rw [← Real.sqrt_mul (by positivity),← Real.sqrt_sq (by positivity : 0 ≤ 7*x^7),
      ← Real.sqrt_mul (sq_nonneg _)]
    apply Real.sqrt_le_sqrt
    dsimp [x]
    exact_mod_cast hrad
  let y := Real.sqrt ((d:ℝ)*W)
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  rw [mul_assoc (1000000000000 * (N:ℝ)^58)]
  apply (add_le_add hs' (mul_le_mul_of_nonneg_left hr (by positivity :
    0 ≤ 1000000000000*x^58))).trans
  calc
    _ = 7000000000017*x^65*y := by ring
    _ ≤ passRate n * y := by unfold passRate; gcongr; norm_num

variable {V : Type} [Fintype V] {G : SimpleGraph V} {s t : V} {c : V → ℕ}

theorem length_volume (p : G.Walk s t) (hp : p.IsPath) (hc : ∀ v, 1 ≤ c v) :
    p.length+1 ≤ Terminal.volume G s c := by
  classical
  have hs : p.support.toFinset ⊆ zone G s := by
    intro x hx
    exact (mem_zone _ _ _).mpr (Walk.reachable_of_mem_support p.start_mem_support
      (List.mem_toFinset.mp hx))
  calc
    _ = p.support.toFinset.card := by rw [List.toFinset_card_of_nodup hp.support_nodup]; simp
    _ ≤ (zone G s).card := Finset.card_le_card hs
    _ = ∑ _x ∈ zone G s, 1 := by simp
    _ ≤ _ := Finset.sum_le_sum (fun x _ => hc x)

namespace CutPlan.Calls

def passLoad {Q : CutPlan G} {r L : ℕ} (C : Q.Calls r L) (σ : Q.Seeds) (c : V → ℕ)
    (b : Q.Control r L) (ts : List (ℕ × V)) :=
  let a := Q.start r L
  (((C.trace (duration a b ts) a).length + 1:ℕ):ℝ) + C.totalLoad σ c a b ts

end CutPlan.Calls

/-- Even the last crossing before rejection is included. The extra
control unit pays for testing termination or rejecting the next entry.
The square root contains only the original source component. -/
theorem run_allowance (p : G.Walk s t) (hp : p.IsPath) (T a : ℕ) (hT : 0 < T)
    (hu : T ≤ 8*p.length) (hn : a+17 ≤ Nat.clog 2 (Fintype.card V))
    (hc : ∀ z, 1 ≤ c z) (hw : ∑ v, c v ≤ 2*(Fintype.card V)^2)
    (hv : (scheme p T a).Valid) :
    let n := Fintype.card V
    let Q := scheme p T a
    let r := width n
    let L := SeedWalk.trials (confidence n a)
    ∀ {σ : Q.Seeds} {f : V ↪ Bits r} {τ : Fin L → Seed r} {R : Answers V r L},
      R.Correct σ f c τ → Q.rootOK σ → Q.Safe σ → Q.h Q.m = 1 →
      Q.Tagged σ f c τ →
      ∀ {write b m out ts},
        (R.calls σ f).Guarded (Q.N^12*T) write (Q.start r L) 0 b m out ts →
        (R.calls σ f).Bounded (memory n a) (Q.N^12*T) write (Q.start r L) 0 b m out ts ∧
        (R.calls σ f).passLoad σ c b ts ≤ passRate n *
          Real.sqrt ((p.length:ℝ)*Terminal.volume G s c) := by
  intro n Q r L σ f τ R hR hr hs hm ht write b m out ts h
  refine ⟨(run_bounded p hp T a hu hn hc hw hv hR hr hs hm ht).mp h,?_⟩
  obtain ⟨_,hdepth,hL,hN⟩ := scheme_depth p hp T a hu hn
  obtain ⟨hlog,htr,hM⟩ := log_power n a _ hn hw
  have hN' : 1 ≤ Q.N := le_trans (by decide) hN
  have hf := Q.load_power L _ hN' hdepth hL htr hM
  obtain ⟨hl,_,hcnt,hb,_⟩ := hR.steps hv hr hs hm hc ht h
  have hwork := (hR.load hv hr hs hm hc ht h).2
  refine (add_le_add le_rfl (hwork.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hf (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)))).trans ?_
  apply pass_arith hN' hlog hdepth hu (by omega) (Nat.le_of_succ_le (length_volume p hp hc))
  omega

end PathPrinting.Forest
