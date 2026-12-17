module

public import PathPrinting.ReadLevel

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.CutPlan.Entries.Archive

open SimpleGraph Hash Direction Recovery
variable {V I : Type} [Fintype V] {G : SimpleGraph V} {Q : CutPlan G}
  {σ : Q.Seeds} {r L : ℕ} {E : Q.Entries σ I} {c : V → ℕ}
  {p : I → Option I} {f : V ↪ Bits r} {τ : Fin L → Seed r}
  (D : E.Archive c p f τ) {s : I → Stack r L}

private lemma at_ancestor {i v : I} (h : E.Below i v) :
    baseAt σ c (E.pin i) (E.level v) = E.base c v :=
  (baseAt_move σ c h.2 le_rfl).symm

/-- The levels used by preparation, tag encoding and replay are exactly
those paid for by a two-generation charge. The factor three covers all
coincidences at the implicit root. -/
theorem local_fee (hl : E.Lineage s D.tag D.par)
    (hd : ∀ i v, p i = some v → (E.level v).val = latest (s i)) :
    E.Local c p (fun i => fee σ c (s i,E.pin i)) (3*Q.feeFactor L) := by
  intro i
  have root (u : I) (hu : p u = none) : s u = [] := by
    have hlen := (hl.depth u).symm.trans (D.first _ hu).1
    exact List.length_eq_zero_iff.mp hlen
  have hown : baseAt σ c (E.pin i) (s i).length = E.base c i := by
    rw [← hl.depth]; rfl
  have hpos (j : I) : 0 ≤ E.base c j := Real.sqrt_nonneg _
  have hbill : bill σ c (E.pin i) (s i) ≤
      3 * (E.base c i + charge p (E.base c) i + charge p (charge p (E.base c)) i) := by
    rw [bill,hown]
    cases hi : p i with
    | none =>
      have he := root i hi
      rw [he] at hown
      simp only [he,latest,readLevel,saved,Option.map_none,Option.getD_none,List.length_nil,
        charge,hi] at hown ⊢
      linarith
    | some v =>
      have hiv := (D.links.ancestor hi).1
      rw [← hd i v hi,at_ancestor hiv,D.readLevel_eq hl hi]
      simp only [charge,hi,Option.map_some,Option.getD_some]
      cases hv : p v with
      | none =>
        have he : latest (s v) = (E.level v).val := by
          rw [root v hv,(D.first _ hv).1]; rfl
        rw [he,at_ancestor hiv]
        simp only [Option.map_none,Option.getD_none]
        linarith [hpos i,hpos v]
      | some u =>
        rw [← hd v u hv,at_ancestor (below_trans hiv (D.links.ancestor hv).1)]
        simp only [Option.map_some,Option.getD_some]
        linarith [hpos i,hpos v,hpos u]
  exact (mul_le_mul_of_nonneg_left hbill (Q.feeFactor_nonneg L)).trans (by ring_nf; exact le_rfl)

end PathPrinting.Forest.CutPlan.Entries.Archive
