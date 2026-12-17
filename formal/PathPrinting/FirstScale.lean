module

public import PathPrinting.ScaleTable
public import PathPrinting.RootClock
public import PathPrinting.ScaleCost

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Terminal

open SimpleGraph Slots Schedule
variable {V : Type} [Fintype V] {G : SimpleGraph V} {s t : V} {K M : ℕ}

abbrev Scales (K : ℕ) := Fin (scaleCap K+1)

def dyadic (i : Scales K) : ℕ := 2^i.val

theorem volume_pos (G : SimpleGraph V) (x : V) {c : V → ℕ} (hc : ∀ v, 1 ≤ c v) :
    1 ≤ volume G x c := by
  have hw := terminal_mass_ge G x c hc
  rw [terminal_mass] at hw
  unfold volume
  exact_mod_cast hw

theorem clock_enough {h W : ℕ} (hk : 0 < K) (hm : 0 < M) (hh : h ≤ 8*K) (hw : W ≤ M) :
    256*(h:ℝ)*W ≤ (Calibration.clock (clockCap K M))^2 := by
  apply le_trans _ (caps K M hk hm).2.2.1
  have h' : 256*h*W ≤ 2048*K*M := by
    calc
      _ ≤ 256*(8*K)*M := by gcongr
      _ = _ := by ring
  exact_mod_cast h'

def choose (e : Scales K → Index M → ℝ) : ℕ :=
  chosenScale (fun i => reading (e i))

def cost (n : ℕ) (e : Scales K → Index M → ℝ) : ℕ :=
  prefixWork (fun i => reading (e i)) (fun i => powers n (e i))

def Scaled (K d W n : ℕ) {J : ℕ} (e : Scales K → Index J → ℝ) : Prop :=
  let r := fun i => reading (e i)
  (∀ i ≤ crossing r, ∃ j, first (e i) (1/128) = some j) ∧
  1/2 ≤ r (crossing r) ∧ (∀ j < crossing r, r j < 1/2) ∧
  d ≤ choose e ∧ choose e ≤ 8*d ∧ choose e ≤ 8*K ∧
  (cost n e : ℝ) ≤ (scaleCap K + 1:ℕ) * ((n:ℝ)*2304) * Real.sqrt (4*d*W)

theorem scale_cap (hk : 0 < K) (hm : 0 < M) (n : ℕ)
    (e : Scales K → Index (clockCap K M) → ℝ) :
    (cost n e : ℝ) ≤ (scaleCap K + 1:ℕ) * (n * (72 * (128 * Real.sqrt ((K:ℝ)*M)))) := by
  have hh : cost n e ≤ (scaleCap K+1)*(n*(72*tick (clockCap K M))) :=
    prefixWork_le _ _ _ (fun i => powers_cap _ (e i))
  apply (Nat.cast_le (α := ℝ) |>.mpr hh).trans
  simp only [Nat.cast_mul,Nat.cast_ofNat]
  gcongr
  exact (caps K M hk hm).2.2.2

/-- The scale estimator is given upper bounds K and M. Its readings,
stopping rule and charges do not use the witness path or its length. -/
theorem first_scale (hG : G.IsAcyclic) (p : G.Walk s t) (hp : p.IsPath) (hne : s ≠ t)
    (c : V → ℕ) (hc : ∀ v, 1 ≤ c v) (hports : ∀ v, ports G v ≤ c v)
    (hk : p.length ≤ K) (hw : volume G s c ≤ M) (δ : ℝ) (hδ : 0 < δ) :
    let J := clockCap K M
    let n := trials (Scales K) J δ
    (law (fun _ : Scales K => G) s t c dyadic J).real
      {ω | ¬ Scaled K p.length (volume G s c) n (reports n ω)} ≤ δ := by
  intro J n
  have hd : 1 ≤ p.length := by cases p <;> simp_all
  have hk' : 0 < K := hd.trans hk
  have hm : 0 < M := (volume_pos G s hc).trans hw
  have hcaps := caps K M hk' hm
  have hbound (i : Scales K) : 256*(dyadic i:ℝ)*volume G s c ≤ (Calibration.clock J)^2 := by
    apply clock_enough hk' hm _ hw
    have hi : dyadic i ≤ 2^scaleCap K :=
      Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ i.isLt)
    exact hi.trans (hcaps.2.1.trans (by omega))
  have h := family hG p hp hne (fun _ : Scales K => G) (fun _ => le_rfl) c hc hports
    dyadic (fun _ => one_le_pow₀ (by decide)) J hbound δ hδ
  apply (MeasureTheory.measureReal_mono ?_).trans h
  intro ω hbad hg
  let e := reports n ω
  have hready (i : Scales K) : Ready G s t p.length (volume G s c) (dyadic i) n (e i) := hg i
  have he (i : Scales K) : |reading (e i) - (2:ℝ)^i.val / ((2:ℝ)^i.val + p.length)| < 1/24 := by
    simpa only [dyadic,Nat.cast_pow,Nat.cast_ofNat] using (hready i).2.1 p.reachable
  obtain ⟨hl,hu,low,high,hcost⟩ := scale_work (fun i => reading (e i)) (fun i => powers n (e i))
    p.length (volume G s c) ((n:ℝ)*2304) hd ((Nat.mul_le_mul_left 2 hk).trans hcaps.1)
    (by positivity) (by positivity) he
    (fun i => by simpa only [dyadic,Nat.cast_pow,Nat.cast_ofNat] using (hready i).2.2.2)
  exact hbad ⟨fun i _ => (hready i).1,hl,hu,low,high,high.trans (Nat.mul_le_mul_left 8 hk),hcost⟩

end PathPrinting.Forest.Terminal
