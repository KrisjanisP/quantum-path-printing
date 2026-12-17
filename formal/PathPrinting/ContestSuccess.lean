module

public import PathPrinting.ContestOnline

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph GraphFlow Balls Locality Slots

namespace Kit
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {s t : V} {o : G.Walk s t}
  {f : Span o.length → V → ℝ} {c : V → ℕ} {R : Rules} {A : Kit} {μ ε ζ : ℝ}

/-- A conditional per-call split guarantee. The interval, resistance and
cost allowance are shared by all realizations of the backup interface. -/
def Selects (A : Kit) (R : Rules) (c : V → ℕ) (o : G.Walk s t) (μ ε ζ : ℝ)
    (f : Span o.length → V → ℝ) :=
  ∀ (D : SimpleGraph V) (hDG : D ≤ G) ⦃x y : V⦄ (w : D.Walk x y),
    Witness w μ → (w.mapLe hDG).IsSubwalk o → 0 < w.length →
    ∃ (J : Span o.length) (Z : ℝ), J.len = w.length ∧ o.getVert J.left = x ∧
      o.getVert J.right = y ∧ IsResistance D x y Z ∧
      ∀ {I S : Type} (read : Fetch V I) (r : Runner V I S) (grant : A.Setting → Paid ℕ)
        (W B : ℝ), Represents D read → 0 ≤ W → 0 ≤ B →
        A.Funded G c R w read r grant (A.fee R c f J) Z ζ W B ε →
        Paid.Meets (A.online G D c x y R read r grant) (Chosen D x y R)
          (A.racePrice (A.fee R c f J) W B) ε

theorem Inspects.selects (h : A.Inspects R c o μ (ε/3) ζ f)
    (he : 0 < ε) (hz : ζ < 1) (hη : 5*ζ ≤ lightRate R.q R.D R.ξ) :
    A.Selects R c o μ ε ζ f := by
  intro D hDG x y w hw hwo hl
  obtain ⟨J,Z,hi,hx,hy,hZ,hgood⟩ := h D hDG w hw hwo hl
  refine ⟨J,Z,hi,hx,hy,hZ,?_⟩
  intro I S read r grant W B hs hw' hb hf
  rw [online_eq]
  exact race_meets he hz hη hs hZ hw' hb hf hgood

end Kit

/-- Finite measured selection with a streaming tournament. Constructing
the budget and proving that the recursive writers finish under it are
the remaining hypotheses of `Kit.Selects`. -/
theorem contest_success {β : ℝ} (hb : 0 < β) (h1 : β ≤ 1) :
    ∃ R : Rules, R.Fixed ∧ R.γ ≤ β/(32+33*β) ∧ R.q = quota (rootDensity β) R.γ ∧
      0 < lightRate R.q R.D R.ξ ∧
      ∀ ζ ε : ℝ, 0 < ζ → ζ < 1 → 5*ζ ≤ lightRate R.q R.D R.ξ → 0 < ε →
      ∀ (n : ℕ) (M : ℝ) (draw run : ℕ),
        ∃ A : Kit, A.Fits R M (ε/3/2/2) ∧ A.b.n = n ∧ A.b.drawPrice = draw ∧ A.b.runPrice = run ∧
          ∀ {V : Type} [DecidableEq V] [Fintype V] (G : SimpleGraph V) (c : V → ℕ) {s t : V}
            (p o : G.Walk s t), Fintype.card V ≤ n → p.IsPath → DeletionCount p β →
            Capacity G c → OnePin.mass (cut G s (weight c)) ≤ M → o.length = G.dist s t →
            Witness p (rootDensity β) ∧
              ∃ f, Profiles o R.reach (A.P.θ/4) R.γ f ∧ A.Selects R c o (rootDensity β) ε ζ f := by
  obtain ⟨R,hf,hγ,hq,hl,h⟩ := orient_success hb h1
  refine ⟨R,hf,hγ,hq,hl,?_⟩
  intro ζ ε hz hz' hη he n M draw run
  obtain ⟨A,ha,hsize,hd,hr,hgood⟩ := h ζ (ε/3) hz hz' hη (by positivity) n M draw run
  refine ⟨A,ha,hsize,hd,hr,?_⟩
  intro V _ _ G c s t p o hn hP hp hc hM ho
  obtain ⟨hw,f,hprof,hins⟩ := hgood G c p o hn hP hp hc hM ho
  exact ⟨hw,f,hprof,hins.selects he hz' hη⟩

end PathPrinting.Electrical
