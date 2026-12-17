module

public import PathPrinting.LightTrue

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph GraphFlow Balls Locality Slots

theorem Kit.Fits.profiles {β μ M ε : ℝ} {R : Rules} {A : Kit}
    (ha : A.Fits R M ε) (hb : 0 < β) (hm : 0 < μ)
    (hγ : R.γ ≤ β/(32+33*β)) (hq : R.q = quota μ R.γ)
    {V : Type} [Fintype V] {G : SimpleGraph V} {c : V → ℕ} {s t : V} (p o : G.Walk s t)
    (hn : Fintype.card V ≤ A.b.n) (hP : p.IsPath) (hp : DeletionCount p β)
    (hc : Capacity G c) (hM : OnePin.mass (cut G s (weight c)) ≤ M)
    (ho : o.length = G.dist s t) :
    ∃ f, Profiles o R.reach (A.P.θ/4) R.γ f ∧ A.Reliable R c o μ ε f := by
  have hf := ha.fixed
  have hbound : o.length ≤ A.b.n := by
    classical
    have hnodup := (Walk.isPath_def o).mp (o.isPath_of_length_eq_dist ho)
    have hcard : o.support.length ≤ Fintype.card V :=
      (List.toFinset_card_of_nodup hnodup).symm.trans_le (Finset.card_le_univ _)
    rw [Walk.length_support] at hcard
    omega
  obtain ⟨f,hprof⟩ := optimum_profiles p hP hb hp hf.fit.gamma hγ o ho
    (by linarith [hf.fit.reach] : 1 ≤ R.reach) (by linarith [ha.precise.pos] : 0 < A.P.θ/4)
    (by linarith [ha.precise.small])
  exact ⟨f,hprof,ha.reliable hP hb hp hγ hm hq hc hM ho hbound hprof⟩

/-- First-stage correctness for true calls, with fresh preliminary probes,
a measured shared clock, and a public plan for arbitrary positive risk.
The experimental tariffs in `Kit.price` are supplied, not gate counts. -/
theorem light_success {β μ : ℝ} (hb : 0 < β) (hm : 0 < μ) (hu : μ ≤ 1) :
    ∃ R : Rules, R.Fixed ∧ R.γ ≤ β/(32+33*β) ∧ R.q = quota μ R.γ ∧
      0 < lightRate R.q R.D R.ξ ∧
      ∀ ε : ℝ, 0 < ε → ∀ (n : ℕ) (M : ℝ) (draw run : ℕ),
        ∃ A : Kit, A.Fits R M ε ∧ A.b.n = n ∧ A.b.drawPrice = draw ∧ A.b.runPrice = run ∧
          ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (c : V → ℕ) {s t : V}
            (p o : G.Walk s t), Fintype.card V ≤ n → p.IsPath → DeletionCount p β →
            Capacity G c → OnePin.mass (cut G s (weight c)) ≤ M → o.length = G.dist s t →
            ∃ f, Profiles o R.reach (A.P.θ/4) R.γ f ∧ A.Reliable R c o μ ε f := by
  obtain ⟨R,g,hf,hg,hγ,hq,hl⟩ := light_constants hb hm hu
  refine ⟨R,hf,hγ,hq,hl,?_⟩
  intro ε he n M draw run
  obtain ⟨A,ha,hsize,hd,hr⟩ := light_plan hf hg he n M draw run
  refine ⟨A,ha,hsize,hd,hr,?_⟩
  intro V _ G c s t p o hn hP hp hc hM ho
  exact ha.profiles hb hm hγ hq p o (by rwa [hsize]) hP hp hc hM ho

end PathPrinting.Electrical
