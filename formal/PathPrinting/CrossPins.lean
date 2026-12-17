module

public import PathPrinting.CrossLattice
public import PathPrinting.CrossVertex

@[expose] public section
namespace PathPrinting.Blocks
open SimpleGraph GraphFlow Locality PathEnergy

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {x y z a : V} {f : V → ℝ} {L : ℝ}

structure Potential (G : SimpleGraph V) (x y : V) (f : V → ℝ) : Prop where
  left : f x = 1
  right : f y = 0
  unit : ∀ z, f z ∈ Set.Icc (0:ℝ) 1
  minimal : PinnedMin G {x,y} f

theorem potential_exists (h : x ≠ y) (G : SimpleGraph V) : ∃ f, Potential G x y f := by
  classical
  obtain ⟨f,hu,hp,_,hm⟩ := pinned_exists G {x,y} (fun z => if z = y then 0 else 1)
    (by intro z; split <;> simp)
  exact ⟨f,by simpa [h] using hp x (by simp),by simpa using hp y (by simp),hu,hm⟩

theorem reflect_energy (G : SimpleGraph V) (f : V → ℝ) :
    energy G (fun z => 1 - f z) = energy G f := by
  unfold energy
  apply Finset.sum_congr rfl
  intro e _
  induction e using Sym2.ind with | _ u v => simp only [dropSq_mk]; ring

theorem Potential.flip (hf : Potential G x y f) : Potential G y x (fun z => 1 - f z) := by
  refine ⟨by simp [hf.right],by simp [hf.left],fun z => ?_,?_⟩
  · have := hf.unit z
    constructor <;> linarith [this.1,this.2]
  · intro g hg
    rw [reflect_energy,← reflect_energy G g]
    apply hf.minimal
    intro z hz
    rw [hg z (by rwa [Set.pair_comm])]
    ring

/-- Normalize a unit drop and clip. No connectivity of the punctured
graph is assumed. -/
theorem resistance_profile (hl : 0 ≤ L) (hr : ResistanceGE G x y L) :
    ∃ h : V → ℝ, h x = 1 ∧ h y = 0 ∧ (∀ v, 0 ≤ h v) ∧ L * energy G h ≤ 1 := by
  obtain ⟨f,hf,he⟩ := hr
  let h := fun v => Calibration.clip (f v - f y)
  refine ⟨h,by simp [h,hf,Calibration.clip_one],by simp [h,Calibration.clip_zero],
    fun _ => (Calibration.clip_mem _).1,?_⟩
  apply le_trans _ he
  apply mul_le_mul_of_nonneg_left _ hl
  unfold energy
  apply Finset.sum_le_sum
  intro e _
  induction e using Sym2.ind with
  | _ u v =>
    simpa [h] using Calibration.clip_sq_sub (f u - f y) (f v - f y)

/-- Compare only on a short surviving suffix. A disconnected
component away from both pins need not have a canonical voltage. -/
theorem Potential.after (hf : Potential G x y f) (hz : Stop G x y z L) (hl : 0 < L)
    {p : G.Walk a y} (hp : p.IsPath) (hlen : (p.length : ℝ) ≤ L) (hn : z ∉ p.support) :
    f a ≤ f z + 1/10 := by
  rcases hz with rfl|rfl|hr
  · linarith [(hf.unit a).2,hf.left]
  · exact (hn p.end_mem_support).elim
  obtain ⟨h,hx,hy,hpos,he⟩ := resistance_profile (by positivity) hr
  let g := fun v => max (f v) (f z + h v)
  have hge : energy (puncture G z) g ≤ energy (puncture G z) h :=
    truncate_at hf.minimal hf.left hf.right (hf.unit z).1 hx hpos
  have hg : g y = f z := by simp [g,hy,hf.right,max_eq_right (hf.unit z).1]
  have hb := walk_bound _ g _ (hp.transfer (avoiding hn))
  rw [Walk.length_transfer,hg] at hb
  have hm := hb.trans (mul_le_mul hlen hge (energy_nonneg _ _) hl.le)
  have hsq : (g a - f z)^2 ≤ (1/10:ℝ)^2 := by linarith
  have : g a - f z ≤ 1/10 := by nlinarith
  exact (le_max_left _ _ : f a ≤ g a).trans (by linarith)

theorem Potential.before (hf : Potential G x y f) (hz : Stop G x y z L) (hl : 0 < L)
    {p : G.Walk x a} (hp : p.IsPath) (hlen : (p.length : ℝ) ≤ L) (hn : z ∉ p.support) :
    f z - 1/10 ≤ f a := by
  have := hf.flip.after hz.flip hl hp.reverse (by simpa using hlen) (by simpa using hn)
  linarith

end PathPrinting.Blocks
