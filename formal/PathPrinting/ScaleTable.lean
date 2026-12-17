module

public import PathPrinting.SignalProbe
public import PathPrinting.InitialProbe
public import PathPrinting.Amplify

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Terminal

open SimpleGraph Slots Schedule
open scoped PathPrinting.GraphFlow
variable {V I : Type} [Fintype V] {G : SimpleGraph V} {s t : V} {K : ℕ}

def volume (G : SimpleGraph V) (s : V) (c : V → ℕ) := ∑ z ∈ zone G s, c z

def sample (H : SimpleGraph V) (s t : V) (c : V → ℕ) (h K : ℕ) :=
  (terminalLayout H s t c h).probeP K 10 h

def ideal (H : SimpleGraph V) (s t : V) (c : V → ℕ) (h K : ℕ) :=
  (terminalLayout H s t c h).probeQ K h

theorem bias (H : SimpleGraph V) (s t : V) (c : V → ℕ) (h K : ℕ) (j : Index K) :
    |sample H s t c h K j - ideal H s t c h K j| ≤ 1/512 := by
  have hb := (terminalLayout H s t c h).probe_bias K 10 h (1/64) (by norm_num) j
  exact hb.trans (by norm_num)

def Ready (H : SimpleGraph V) (s t : V) (d W h n : ℕ) (e : Index K → ℝ) : Prop :=
  (∃ i, first e (1/128) = some i) ∧
  (H.Reachable s t → |reading e - (h:ℝ)/(h+(d:ℝ))| < 1/24) ∧
  ((¬ H.Reachable s t) → |reading e| < 1/24) ∧
  (powers n e : ℝ) ≤ n * 2304 * Real.sqrt ((h:ℝ)*W)

theorem ready (hG : G.IsAcyclic) (p : G.Walk s t) (hp : p.IsPath) (hne : s ≠ t)
    {H : SimpleGraph V} (hHG : H ≤ G) (c : V → ℕ)
    (hc : ∀ v, 1 ≤ c v) (hports : ∀ v, ports G v ≤ c v)
    (h n : ℕ) (hh : 1 ≤ h) (e : Index K → ℝ)
    (hcap : 256*(h:ℝ)*volume G s c ≤ (Calibration.clock K)^2)
    (ha : ∀ j, |e j - ideal H s t c h K j| ≤ 1/512+1/512) :
    Ready H s t p.length (volume G s c) h n e := by
  classical
  let L := terminalLayout H s t c h
  have hmass : OnePin.mass (cut G s (fun z => (c z : ℝ))) = volume G s c :=
    terminal_mass _ _ _
  rw [← hmass] at hcap
  obtain ⟨hi,hF,hd,hcost⟩ := signal L hHG s _ h n e (by exact_mod_cast hh)
    (fun v => Nat.cast_nonneg _) (terminal_valid hHG s t hne c hc hports h hh)
    (Search.net_ok H) Reachable.rfl p.reachable (terminal_mass_ge G s c hc) hcap ha
  rw [hmass] at hcost
  refine ⟨hi,?_,hd,hcost⟩
  rintro ⟨q⟩
  have he : q.bypass.mapLe hHG = p := Subtype.mk.inj
    (hG.subsingleton_path s t |>.elim ⟨_,q.bypass_isPath.mapLe _⟩ ⟨_,hp⟩)
  have hlen : q.bypass.length = p.length := by rw [← he]; simp
  obtain ⟨F,hflow,henergy,_⟩ := GraphFlow.exists_electric_eq_path H (Search.net H)
    (Search.net_ok H) (hG.anti hHG) q.bypass q.bypass_isPath
  rw [← hlen,← henergy]
  exact hF F hflow

variable [Fintype I]

def trials (I : Type) [Fintype I] (K : ℕ) (δ : ℝ) :=
  Search.trialsFor (Fintype.card (I × Index K)) δ

def law (H : I → SimpleGraph V) (s t : V) (c : V → ℕ) (h : I → ℕ) (K : ℕ) :=
  Confidence.batch (fun j : I × Index K => sample (H j.1) s t c (h j.1) K j.2)
    (fun j => (terminalLayout (H j.1) s t c (h j.1)).probeP_mem K 10 (h j.1) j.2)

instance law_probability (H : I → SimpleGraph V) (s t : V) (c : V → ℕ) (h : I → ℕ)
    (K : ℕ) : MeasureTheory.IsProbabilityMeasure (law H s t c h K) := by
  exact Confidence.batch_probability _ _

def reports (n : ℕ) (ω : I × Index K → ℕ → Bool) (i : I) (j : Index K) :=
  Confidence.estimate n ω (i,j)

/-- A family chosen before drawing the measurement streams. The
connectivity predicate is only in the conclusion, never a promise
about the thinned graphs. -/
theorem family [Nonempty I] (hG : G.IsAcyclic) (p : G.Walk s t) (hp : p.IsPath)
    (hne : s ≠ t) (H : I → SimpleGraph V) (hHG : ∀ i, H i ≤ G)
    (c : V → ℕ) (hc : ∀ v, 1 ≤ c v) (hports : ∀ v, ports G v ≤ c v)
    (h : I → ℕ) (hh : ∀ i, 1 ≤ h i) (K : ℕ)
    (hcap : ∀ i, 256*(h i:ℝ)*volume G s c ≤ (Calibration.clock K)^2)
    (δ : ℝ) (hδ : 0 < δ) :
    let n := trials I K δ
    (law H s t c h K).real {ω | ¬ ∀ i,
      Ready (H i) s t p.length (volume G s c) (h i) n (reports n ω i)} ≤ δ := by
  intro n
  obtain ⟨η,hn,hη,hlog,hsum⟩ := Search.fit_budget (Fintype.card (I × Index K)) 1
    Fintype.card_pos (by decide) δ hδ
  have hb : (Fintype.card (I × Index K) : ℝ)*η ≤ δ :=
    (le_add_of_nonneg_right (by positivity)).trans hsum
  have hl : Real.log (2/η) ≤ 2*(n:ℝ)*(1/512)^2 := by
    apply hlog.trans
    exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
  apply le_trans _ hb
  exact Confidence.batch_spec _ (fun j : I × Index K => ideal (H j.1) s t c (h j.1) K j.2)
    (fun j => (terminalLayout (H j.1) s t c (h j.1)).probeP_mem K 10 (h j.1) j.2)
    (1/512) (1/512) η n hn (by norm_num) hη
    (fun j => bias (H j.1) s t c (h j.1) K j.2) hl
    (fun e => ∀ i, Ready (H i) s t p.length (volume G s c) (h i) n (fun j => e (i,j)))
    (fun e ha i => ready hG p hp hne (hHG i) c hc hports (h i) n (hh i) _ (hcap i)
      (fun j => ha (i,j)))

end PathPrinting.Forest.Terminal
