module

public import PathPrinting.InspectWindows
public import PathPrinting.BudgetProduct

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Inspection
open Electrical SimpleGraph Balls PathEnergy Finset

variable {V : Type} [Fintype V] {D G T : SimpleGraph V} {a b x y : V}
    {p : T.Walk a b} {c : V → ℕ} {P : Settings} {H L N : ℕ}
    {g : V → ℝ} {F : ℕ → V → ℝ} {s : Finset ℕ}

/-- Secondary profiles at one scale. Only the marked starts require
bounded overlap, but the ball guarantee applies at every start. -/
structure Lantern (D : SimpleGraph V) (p : T.Walk a b) (P : Settings) (H : ℕ)
    (s : Finset ℕ) (N : ℕ) (F : ℕ → V → ℝ) : Prop where
  range : ∀ i v, F i v ∈ Set.Icc (0:ℝ) 1
  ball : ∀ i ≤ p.length, ∀ v, ClockReuse.Ball D (p.getVert i) v H → F i v = 1
  energy : ∀ i, PathEnergy.energy D (F i) ≤ P.θ/(64*H)
  overlap : ∀ v, ∑ i ∈ s, (F i v)^2 ≤ (N:ℝ)

def load (P : Settings) (c : V → ℕ) (H : ℕ) (g : V → ℝ) :=
  16*(H:ℝ)/P.θ*OnePin.normSq (weight c) g

/-- The outer profile can be shared by all inspection calls which
stay inside its unit region. The maximum clock is a precondition. -/
structure Canopy (G : SimpleGraph V) (P : Settings) (c : V → ℕ) (L : ℕ)
    (g : V → ℝ) : Prop where
  range : ∀ v, g v ∈ Set.Icc (0:ℝ) 1
  energy : PathEnergy.energy G g ≤ P.θ/(64*L)
  room : load P c L g ≤ (Calibration.clock P.clocks)^2

theorem load_nonneg (h : Precision P) (c : V → ℕ) (H : ℕ) (g : V → ℝ) :
    0 ≤ load P c H g :=
  mul_nonneg (div_nonneg (by positivity) h.pos.le) (OnePin.norm_nonneg _ _ (weight_nonneg _))

theorem load_one (h : Precision P) (hc : Capacity G c) (hH : 1 ≤ H) (hv : g x = 1) :
    1 ≤ load P c H g := by
  have hl : (1:ℝ) ≤ H := by exact_mod_cast hH
  have hf : 1 ≤ 16*(H:ℝ)/P.θ := (le_div_iff₀ h.pos).mpr (by linarith [h.small])
  have hn : 1 ≤ OnePin.normSq (weight c) g := by
    unfold OnePin.normSq
    apply le_trans _ (single_le_sum (f := fun v => weight c v*(g v)^2)
      (fun v _ => mul_nonneg (weight_nonneg c v) (sq_nonneg _)) (mem_univ x))
    simpa [hv] using hc.one x
  exact one_le_mul_of_one_le_of_one_le hf hn

def layered (g : V → ℝ) (F : ℕ → V → ℝ) (i : ℕ) (v : V) := g v * F i v

theorem load_le (h : Precision P) (hH : H ≤ L) (c : V → ℕ)
    (g : V → ℝ) {f : V → ℝ} (hf : ∀ v, f v ∈ Set.Icc (0:ℝ) 1) :
    load P c H (fun v => g v * f v) ≤ load P c L g := by
  apply mul_le_mul _ _ (OnePin.norm_nonneg _ _ (weight_nonneg _))
    (div_nonneg (by positivity) h.pos.le)
  · exact div_le_div_of_nonneg_right (by gcongr) h.pos.le
  · apply sum_le_sum
    intro v _
    rw [mul_pow]
    have h₁ : (f v)^2 ≤ 1 := by nlinarith [(hf v).1,(hf v).2]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (sq_nonneg _) h₁) (weight_nonneg _ _)

def unitFee (P : Settings) (c : V → ℕ) (H : ℕ) (g : V → ℝ) (F : ℕ → V → ℝ)
    (i : ℕ) := effort P (load P c H (layered g F i))

theorem Lantern.shade (h : Lantern D p P H s N F) (hP : Precision P)
    (hc : Capacity G c) (hd : D ≤ G) (ht : T ≤ D) (hH : 1 ≤ H) (hl : H ≤ L)
    (hg : Canopy G P c L g) (ho : ∀ v ∈ p.support, g v = 1)
    (q : T.Walk x y) (hq : q.IsSubwalk p) (hlen : q.length ≤ H) :
    Shade P c D H q (unitFee P c H g F (index p x)) := by
  let i := index p x
  have hi := index_spec (hq.support_subset q.start_mem_support)
  have ht' (v) (hv : v ∈ q.support) : layered g F i v = 1 := by
    have hb : ClockReuse.Ball D (p.getVert i) v H := by
      rw [show p.getVert i = x from hi.1]
      exact inside_walk ht q hlen v hv
    rw [layered,ho v (hq.support_subset hv),h.ball i hi.2 v hb,one_mul]
  refine ⟨layered g F i,load P c H (layered g F i),ht',?_,
    load_one hP hc hH (ht' _ q.start_mem_support),?_,
    (load_le hP hl c g (h.range i)).trans hg.room,le_rfl⟩
  · have hh : (0:ℝ) < H := by exact_mod_cast hH
    have he := (ClockReuse.energy_mono D G g hd).trans
      (hg.energy.trans (div_le_div_of_nonneg_left hP.pos.le
        (by positivity : 0 < 64*(H:ℝ)) (by gcongr)))
    apply (product_energy D g (F i) hg.range (h.range i)).trans
    have hθ : P.θ/(16*(H:ℝ)) = 4*(P.θ/(64*H)) := by ring
    rw [hθ]
    linarith [h.energy i]
  · unfold load
    exact le_of_eq (by field_simp [hP.pos.ne'])

end PathPrinting.Blocks.Inspection
