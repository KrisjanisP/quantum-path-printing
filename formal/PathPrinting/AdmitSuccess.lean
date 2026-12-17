module

public import PathPrinting.AdmitRule

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph GraphFlow Balls Locality Slots

namespace Kit
variable {V : Type} [Fintype V] {G : SimpleGraph V} {s t : V} {o : G.Walk s t}
  {f : Span o.length → V → ℝ} {c : V → ℕ} {R : Rules} {A : Kit} {M μ ε ζ : ℝ}

def Screens (A : Kit) (R : Rules) (c : V → ℕ) (o : G.Walk s t) (μ ε ζ : ℝ)
    (f : Span o.length → V → ℝ) :=
  ∀ (D : SimpleGraph V) (hDG : D ≤ G) ⦃x y : V⦄ (w : D.Walk x y),
    Witness w μ → (w.mapLe hDG).IsSubwalk o → 0 < w.length →
    ∃ (I : Span o.length) (Z : ℝ), I.len = w.length ∧ o.getVert I.left = x ∧
      o.getVert I.right = y ∧ IsResistance D x y Z ∧
      Paid.Meets (A.screen G D c x y R)
        (fun z => A.Live G c w R (A.fee R c f I) z.1 ∧ A.Screened w R Z ζ z.2)
        (A.screenPrice (A.fee R c f I)) ε

theorem Reliable.screen (h : A.Reliable R c o μ (ε/2) f) (ha : A.Fits R M (ε/2))
    (he : 0 < ε) (hm : 0 < μ) (hq : R.q = quota μ R.γ)
    (hz : 0 < ζ) (hz' : ζ < 1) (hgap : 4*(5*A.P.θ) < R.γ*ζ/64) :
    A.Screens R c o μ ε ζ f := by
  intro D hDG x y w hw hwo hl
  obtain ⟨I,Z,hi,hx,hy,hZ,hgood⟩ := h D hDG w hw hwo hl
  have ht : 0 ≤ A.fee R c f I := by unfold fee Locality.allowance Locality.rate; positivity
  exact ⟨I,Z,hi,hx,hy,hZ,ha.screen_meets he hw hm hq ht hz hz' hgap hgood⟩

end Kit

/-- Either return a balanced witness edge or establish large deficit and
produce a row satisfying the resistance cutoff with a central witness
occurrence. No decision about the orientation of that row is made here. -/
theorem screen_success {β : ℝ} (hb : 0 < β) (h1 : β ≤ 1) :
    ∃ R : Rules, R.Fixed ∧ R.γ ≤ β/(32+33*β) ∧ R.q = quota (rootDensity β) R.γ ∧
      0 < lightRate R.q R.D R.ξ ∧
      ∀ ζ ε : ℝ, 0 < ζ → ζ < 1 → 0 < ε → ∀ (n : ℕ) (M : ℝ) (draw run : ℕ),
        ∃ A : Kit, A.Fits R M (ε/2) ∧ A.b.n = n ∧ A.b.drawPrice = draw ∧ A.b.runPrice = run ∧
          ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (c : V → ℕ) {s t : V}
            (p o : G.Walk s t), Fintype.card V ≤ n → p.IsPath → DeletionCount p β →
            Capacity G c → OnePin.mass (cut G s (weight c)) ≤ M → o.length = G.dist s t →
            Witness p (rootDensity β) ∧
              ∃ f, Profiles o R.reach (A.P.θ/4) R.γ f ∧ A.Screens R c o (rootDensity β) ε ζ f := by
  obtain ⟨hm,hu,hd⟩ := root_density hb h1
  obtain ⟨R,g,hf,hg,hγ,hq,hl⟩ := light_constants hb hm hu
  refine ⟨R,hf,hγ,hq,hl,?_⟩
  intro ζ ε hz hz' he n M draw run
  obtain ⟨A,ha,hsize,hd',hr,hgap⟩ := admission_plan hf hg hz he n M draw run
  refine ⟨A,ha,hsize,hd',hr,?_⟩
  intro V _ G c s t p o hn hP hp hc hM ho
  obtain ⟨f,hprof,hrel⟩ := ha.profiles hb hm hγ hq p o (by rwa [hsize]) hP hp hc hM ho
  exact ⟨witness_of_count p hP hb hp hd,f,hprof,hrel.screen ha he hm hq hz hz' hgap⟩

end PathPrinting.Electrical
