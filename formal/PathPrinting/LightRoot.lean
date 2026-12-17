module

public import PathPrinting.LightSuccess

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph GraphFlow Balls Locality Slots

def rootDensity (β : ℝ) := β*(β/(32+33*β))

theorem root_density {β : ℝ} (hb : 0 < β) (h1 : β ≤ 1) :
    0 < rootDensity β ∧ rootDensity β ≤ 1 ∧ rootDensity β * Flow.lengthFactor β ≤ β := by
  have hg : β/(32+33*β) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  unfold rootDensity
  refine ⟨by positivity,(mul_le_of_le_one_right hb.le hg).trans h1,?_⟩
  rw [mul_assoc]
  exact mul_le_of_le_one_right hb.le (gamma_factor hb le_rfl)

private theorem self_map {V : Type} {G : SimpleGraph V} {x y : V} (p : G.Walk x y) :
    p.mapLe (le_refl G) = p := by
  induction p with
  | nil => rfl
  | cons h t ih => simp [ih]

/-- Instantiate the witness at the root directly from the deletion-count
promise. The input algorithm does not know the path p. -/
theorem light_root {β : ℝ} (hb : 0 < β) (h1 : β ≤ 1) :
    ∃ R : Rules, R.Fixed ∧ R.q = quota (rootDensity β) R.γ ∧
      0 < lightRate R.q R.D R.ξ ∧
      ∀ ε : ℝ, 0 < ε → ∀ (n : ℕ) (M : ℝ) (draw run : ℕ),
        ∃ A : Kit, A.Fits R M ε ∧ A.b.n = n ∧ A.b.drawPrice = draw ∧ A.b.runPrice = run ∧
          ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (c : V → ℕ) {s t : V}
            (p : G.Walk s t), Fintype.card V ≤ n → p.IsPath → DeletionCount p β → s ≠ t →
            Capacity G c → OnePin.mass (cut G s (weight c)) ≤ M →
            p.length = G.dist s t ∧ ∃ (Z : ℝ) (f : Span p.length → V → ℝ) (I : Span p.length),
              IsResistance G s t Z ∧ Profiles p R.reach (A.P.θ/4) R.γ f ∧ I.len = p.length ∧
              Paid.Meets (A.assess G G c s t R)
                (fun z => A.Live G c p R (A.fee R c f I) z.1 ∧ Dial.Outcome p R Z z.2)
                (A.price (A.fee R c f I)) ε := by
  obtain ⟨hm,hu,hd⟩ := root_density hb h1
  obtain ⟨R,hf,_,hq,hl,h⟩ := light_success hb hm hu
  refine ⟨R,hf,hq,hl,?_⟩
  intro ε he n M draw run
  obtain ⟨A,ha,hs,hd',hr,hall⟩ := h ε he n M draw run
  refine ⟨A,ha,hs,hd',hr,?_⟩
  intro V _ G c s t p hn hP hp hne hc hM
  have hw := witness_of_count p hP hb hp hd
  have hpos : 0 < p.length := by
    rw [hw.1]
    exact Nat.pos_of_ne_zero (dist_ne_zero_iff_ne_and_reachable.mpr ⟨hne,p.reachable⟩)
  obtain ⟨f,hf',hrel⟩ := hall G c p p hn hP hp hc hM hw.1
  obtain ⟨I,Z,hi,_,_,hz,hgood⟩ := hrel G le_rfl p hw
    (by rw [self_map]) hpos
  exact ⟨hw.1,Z,f,I,hz,hf',hi,hgood⟩

end PathPrinting.Electrical
