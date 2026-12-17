module

public import PathPrinting.RootStage

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

open SimpleGraph Hash SeedWalk CutPlan Terminal

abbrev Packing (u r : ℕ) := Torus u ≃ Seed r × Bits (2*u-(3*r-1))
abbrev CutPacking (n : ℕ) := Packing (halfSeed n) (hashBits n)
abbrev TagPacking (n : ℕ) := Packing (Direction.side n) (Direction.width n)

def tapeLayouts (n : ℕ) (hn : 0 < Nat.clog 2 n) :
    CutPacking n × TagPacking n := by
  have hr : 0 < hashBits n := by unfold hashBits; omega
  have ht : 0 < Direction.width n := by unfold Direction.width; omega
  exact ⟨pack hr (by unfold hashBits halfSeed; omega),
    pack ht (by unfold Direction.width Direction.side; omega)⟩

theorem packings (n : ℕ) (hn : 0 < Nat.clog 2 n) :
    Nonempty (CutPacking n × TagPacking n) := ⟨tapeLayouts n hn⟩

variable {V : Type} [Fintype V] {G : SimpleGraph V} {s t : V}

def retryMean {A : Type} [Fintype A] (k : ℕ) (risk : (Fin k → A) → ℝ) :=
  avg risk

/-- The risk after a scale has been chosen. The two padding bijections
are fixed before even the first scale measurement is made. -/
def tapeRisk (p : G.Walk s t) (c : V → ℕ) (a K M : ℕ) (δ : ℝ)
    (f : V ↪ Bits (Direction.width (Fintype.card V)))
    (e : CutPacking (Fintype.card V)) (g : TagPacking (Fintype.card V)) (T : ℕ) :=
  let n := Fintype.card V
  let Q := scheme p T (a+3)
  let Ω := Q.CutTape × DirectionTape n (a+3)
  retryMean (A := Ω) (attempts n a) (fun w =>
    wordRisk (Q := Q) f c T (a+3) (fun u : Ω => seeds e u.1) (fun u => seeds g u.2)
      (clockCap K M) δ w)

/-- First-error experiment: scale probes, independent word of tape
pairs, then new root probes at the selected scale on the actual filters.
Component replies inside each guarded pass still obey `Answers.Correct`. -/
def outerRisk (p : G.Walk s t) (c : V → ℕ) (a K M : ℕ) (δ : ℝ)
    (f : V ↪ Bits (Direction.width (Fintype.card V)))
    (e : CutPacking (Fintype.card V)) (g : TagPacking (Fintype.card V)) :=
  startRisk G s t c p.length K M δ (tapeRisk p c a K M δ f e g)

theorem outer_law (hG : G.IsAcyclic) (p : G.Walk s t) (hp : p.IsPath) (hne : s ≠ t)
    (c : V → ℕ) (hc : ∀ v, 1 ≤ c v) (hports : ∀ v, ports G v ≤ c v)
    (hw : ∑ v, c v ≤ 2*(Fintype.card V)^2)
    (a K M : ℕ) (hn : a+20 ≤ Nat.clog 2 (Fintype.card V))
    (hk : p.length ≤ K) (hM : volume G s c ≤ M) (δ : ℝ) (hδ : 0 < δ)
    (f : V ↪ Bits (Direction.width (Fintype.card V)))
    (e : CutPacking (Fintype.card V)) (g : TagPacking (Fintype.card V)) :
    outerRisk p c a K M δ f e g ≤ δ + (1/(Fintype.card V:ℝ)^a + δ) := by
  apply startRisk_le hG p hp hne c hc hports hk hM δ hδ _ _ (by positivity)
  intro T hT hl hu hK
  have hn' : a+3+17 ≤ Nat.clog 2 (Fintype.card V) := by omega
  obtain ⟨hv,hm,_⟩ := scheme_spec hG p hp T (a+3) hl hu hn'
  have ha : 0 < attempts (Fintype.card V) a := Nat.mul_pos (by omega) (by omega)
  refine roots_le (a := a+3) ha hv hne hc hports hT hl hK hM δ hδ ?_
    (print_for hG p hp T a hT hl hu hn c hc hw f e g)
  intro σ τ hr hs ht R hR C write b m out ts h
  exact run_allowance p hp T (a+3) hT hu hn' hc hw hv hR hr hs hm ht h

/-- No distance, volume estimate or good scale is supplied. The graph
size and capacity guard suffice for both clock caps. Increasing the
confidence exponent by two absorbs the three error terms. -/
theorem measured_start (hG : G.IsAcyclic) (p : G.Walk s t) (hp : p.IsPath) (hne : s ≠ t)
    (c : V → ℕ) (hc : ∀ v, 1 ≤ c v) (hports : ∀ v, ports G v ≤ c v)
    (hw : ∑ v, c v ≤ 2*(Fintype.card V)^2)
    (a : ℕ) (hn : a+22 ≤ Nat.clog 2 (Fintype.card V)) :
    let n := Fintype.card V
    let δ := 1/(n:ℝ)^(a+2)
    ∃ (e : CutPacking n) (g : TagPacking n),
      outerRisk p c (a+2) n (2*n^2) δ (vertexLabels V) e g ≤ 1/(n:ℝ)^a := by
  intro n δ
  have hn2 : 2 ≤ n := by
    have hd : 1 ≤ p.length := by cases p <;> simp_all
    exact hd.trans_lt hp.length_lt
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨e,g⟩ := tapeLayouts n (by unfold n; omega)
  have hM : volume G s c ≤ 2*n^2 :=
    (Finset.sum_le_sum_of_subset (Finset.subset_univ (zone G s))).trans hw
  refine ⟨e,g,(outer_law hG p hp hne c hc hports hw (a+2) n (2*n^2) (by omega)
    hp.length_lt.le hM δ (by unfold δ; positivity) (vertexLabels V) e g).trans ?_⟩
  have h3 : 3 ≤ (n:ℝ)^2 := by
    exact_mod_cast le_trans (by decide : 3 ≤ 2^2) (Nat.pow_le_pow_left hn2 2)
  change δ + (δ + δ) ≤ _
  unfold δ
  rw [pow_add]
  field_simp
  linarith

end PathPrinting.Forest
