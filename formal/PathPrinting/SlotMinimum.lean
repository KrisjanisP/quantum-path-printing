module

public import PathPrinting.VertexProjector
public import PathPrinting.EdgeProjector
public import PathPrinting.OnePin
public import PathPrinting.Signal

@[expose] public section
noncomputable section

namespace PathPrinting.Slots
open scoped BigOperators

variable {V A E D : Type} [Fintype V] [Fintype A] [Fintype E] [Fintype D]

def Layout.state (L : Layout V A E D) (h α z : ℝ) (T : Set V) (b : A → ℝ) :
    Space A E D :=
  Reflection.average (edgeProjector A E D) (L.vertexProjector h α T) z (start E D α b)

def Layout.pinCost (L : Layout V A E D) (c : V → ℝ) (h α τ : ℝ)
    (b : A → ℝ) (f : V → ℝ) : ℝ :=
  α^2 * ((∑ a, (b a - f (L.pin a))^2) + (h / 2) *
    (Flow.energy (Flow.grad L.G f) + τ * ∑ v, c v * (f v)^2))

lemma Layout.state_minimum (L : Layout V A E D) (c : V → ℝ) (h α z : ℝ)
    (T : Set V) (b : A → ℝ) (hh : 0 ≤ h) (hz : 0 < z) (hz1 : z < 1)
    (hv : L.Valid c h) :
    ∃ f, (∀ v ∈ T, f v = 0) ∧
      ‖L.state h α z T b‖^2 = L.pinCost c h α (Reflection.penalty z) b f ∧
      ∀ g, (∀ v ∈ T, g v = 0) →
        L.pinCost c h α (Reflection.penalty z) b f ≤
          L.pinCost c h α (Reflection.penalty z) b g := by
  let P := edgeProjector A E D
  let Q := L.vertexProjector h α T
  let w := start E D α b
  let y := L.state h α z T b
  let r := Reflection.witness Q z y
  have hw : P.map w = w := start_fixed α b
  have hm := Reflection.average_minimum P Q z w hz hz1 hw
  change Q.map r = r ∧ Reflection.objective P w r (Reflection.penalty z) = ‖y‖^2 ∧
    ∀ s, Q.map s = s → ‖y‖^2 ≤ Reflection.objective P w s (Reflection.penalty z) at hm
  obtain ⟨f, hf, hfr⟩ := (L.vertex_fixed h α T r).1 hm.1
  have hobj (g : V → ℝ) : Reflection.objective P w (L.lift h α g) (Reflection.penalty z) =
      L.pinCost c h α (Reflection.penalty z) b g := L.slot_objective c h α _ b g hh hv
  refine ⟨f, hf, ?_, ?_⟩
  · rw [← hobj f, hfr, hm.2.1]
  · intro g hg
    rw [← hobj f, hfr, hm.2.1, ← hobj g]
    apply hm.2.2
    exact (L.vertex_fixed h α T _).2 ⟨g, hg, rfl⟩

lemma clock_z {J : ℝ} (hJ : 2 ≤ J) : 0 < 1 - 1/J ∧ 1 - 1/J < 1 := by
  have hJ0 : 0 < J := by linarith
  have h : 1/J < 1 := (div_lt_one hJ0).2 (by linarith)
  have hpos : 0 < 1/J := div_pos zero_lt_one hJ0
  constructor <;> linarith

lemma clock_penalty {J : ℝ} (hJ : 2 ≤ J) :
    Reflection.penalty (1-1/J) = OnePin.clockTau J :=
  OnePin.clock_tau_identity hJ

omit [Fintype D] in
lemma Layout.one_pin_cost (L : Layout V Unit E D) (c : V → ℝ) (h τ : ℝ) (f : V → ℝ) :
    L.pinCost c h 1 τ (fun _ => 1) f =
      OnePin.reading h τ c (fun g => Flow.energy (Flow.grad L.G g)) (L.pin ()) f := by
  simp [Layout.pinCost, OnePin.reading, OnePin.normSq]

lemma Layout.one_pin_minimum (L : Layout V Unit E D) (c : V → ℝ) (h J : ℝ) (T : Set V)
    (hh : 0 ≤ h) (hJ : 2 ≤ J) (hv : L.Valid c h) :
    ∃ f, OnePin.Minimizer h (OnePin.clockTau J) c
        (fun g => Flow.energy (Flow.grad L.G g)) (L.pin ()) T f ∧
      ‖L.state h 1 (1-1/J) T (fun _ => 1)‖^2 =
        OnePin.reading h (OnePin.clockTau J) c
          (fun g => Flow.energy (Flow.grad L.G g)) (L.pin ()) f := by
  obtain ⟨f, hf, he, hm⟩ := L.state_minimum c h 1 (1-1/J) T (fun _ => 1)
    hh (clock_z hJ).1 (clock_z hJ).2 hv
  rw [clock_penalty hJ, L.one_pin_cost] at he
  simp only [clock_penalty hJ, L.one_pin_cost] at hm
  exact ⟨f, ⟨hf, hm⟩, he⟩

def scale : ℝ := 1 / Real.sqrt 2

def signs (s : ℝ) (i : Bool) : ℝ := if i then 1 else s

lemma scale_sq : scale^2 = 1/2 := by
  have hp : (Real.sqrt (2 : ℝ))^2 = 2 := Real.sq_sqrt (by norm_num)
  have hn : Real.sqrt (2 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  unfold scale
  field_simp
  nlinarith

def Layout.twoState (L : Layout V Bool E D) (h J s : ℝ) : Space Bool E D :=
  L.state h scale (1-1/J) ∅ (signs s)

omit [Fintype D] in
lemma Layout.two_pin_cost (L : Layout V Bool E D) (c : V → ℝ) (h τ s : ℝ) (f : V → ℝ) :
    L.pinCost c h scale τ (signs s) f =
      Signal.cost L.G (L.pin true) (L.pin false) c (h/2) τ s f / 2 := by
  simp [Layout.pinCost, scale_sq, signs, Signal.cost]
  ring

lemma Layout.two_pin_minimum (L : Layout V Bool E D) (c : V → ℝ) (h J s : ℝ)
    (hh : 0 ≤ h) (hJ : 2 ≤ J) (hv : L.Valid c h) :
    ∃ f, (∀ g, Signal.cost L.G (L.pin true) (L.pin false) c (h/2)
          (OnePin.clockTau J) s f ≤ Signal.cost L.G (L.pin true) (L.pin false) c (h/2)
          (OnePin.clockTau J) s g) ∧
      ‖L.twoState h J s‖^2 = Signal.cost L.G (L.pin true) (L.pin false) c (h/2)
        (OnePin.clockTau J) s f / 2 := by
  obtain ⟨f, _, he, hm⟩ := L.state_minimum c h scale (1-1/J) ∅ (signs s)
    hh (clock_z hJ).1 (clock_z hJ).2 hv
  simp only [clock_penalty hJ, L.two_pin_cost] at he hm
  refine ⟨f, ?_, he⟩
  intro g
  have h := hm g (by simp)
  linarith

end PathPrinting.Slots
