module

public import PathPrinting.MaskTrack
public import PathPrinting.MaskCuts

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Thin
open Kruskal SimpleGraph Finset SeedWalk

variable {Ω V : Type} [Fintype V] {G : SimpleGraph V} {s t : V} {w a l : ℕ}
    {b : Ω → Sym2 V → Bool} {r ν δ : ℝ}

omit [Fintype V] in
theorem absent {f : Sym2 V → ℕ} {e : Sym2 V} {j : ℕ} (he : e ∈ G.edgeSet) :
    e ∉ (below G f j).edgeSet ↔ j ≤ f e := by
  simp [below,edgeSet_deleteEdges,he]

omit [Fintype V] in
theorem before_update (G : SimpleGraph V) (b : Ω → Sym2 V → Bool)
    (z : Fin l → Ω) (j : Fin l) (ω : Ω) :
    below G (birth b (Function.update z j ω)) j = below G (birth b z) j := by
  have he (e : Sym2 V) : j.val ≤ birth b (Function.update z j ω) e ↔ j.val ≤ birth b z e := by
    classical
    simpa [pending] using (Finset.ext_iff.mp (pending_update b z {e} j ω) e)
  unfold below
  rw [show {e | j.val ≤ birth b (Function.update z j ω) e} =
      {e | j.val ≤ birth b z e} from Set.ext he]

def Few (G : SimpleGraph V) (s t : V) (f : Sym2 V → ℕ) (l a : ℕ) : Prop :=
  ∀ j < l, (below G f (j+1)).Reachable s t → (closed G s t (below G f j)).card ≤ 2*a

variable [Fintype Ω] [Nonempty Ω]

/-- Failure-growth substitute. Condition on the old graph and use one
count estimate for its chosen barriers. The new layer needs no
independence between different wires or blocks. -/
theorem Layer.few (h : Layer b r ν δ a) (hw : Bounded (core G s t) w)
    (hs : (1-r+ν)*(3*w+1:ℝ) ≤ 1/2) (l : ℕ) :
    chance {z : Fin l → Ω | ¬ Few G s t (birth b z) l a} ≤ l*δ := by
  unfold Few
  apply adaptive (fun j z => (below G (birth b z) (j+1)).Reachable s t →
    (closed G s t (below G (birth b z) j)).card ≤ 2*a)
  intro j z
  let D := below G (birth b z) j
  obtain ⟨E,hc,hE,ht⟩ := barriers hw D
  apply le_trans _ (h.tail E)
  apply chance_mono
  intro ω hω hg
  apply hω
  intro hr
  rw [before_update]
  let T := below G (birth b (Function.update z j ω)) (j.val+1)
  have hcard : (closed G s t D).card ≤ (hits b ω E).card := by
    apply charge (G := G) (s := s) (t := t) (fun _ h => closed_block h)
    intro S hS
    obtain ⟨e,he,hi,hm⟩ := ht T (below_le _ _ _) hr S hS
    refine ⟨e,mem_filter.mpr ⟨he,?_⟩,hi⟩
    by_contra hn
    have hd := (hE e he).2
    unfold D at hd
    rw [← before_update G b z j ω] at hd
    have hold := (birth_ge _ _ _ _ j.isLt.le).mp ((absent (hE e he).1).mp hd)
    apply (absent (hE e he).1).mpr _ hm
    apply (birth_ge _ _ _ _ j.isLt).mpr
    intro k hk
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hk|hk
    · exact hold k hk
    · rw [Fin.ext hk,Function.update_self]
      exact Bool.not_eq_true _ |>.mp hn
  have hp : 0 ≤ 1-r+ν := by linarith [h.rate.2,h.rel]
  have hc' : (E.card:ℝ) ≤ (closed G s t D).card * (3*w+1:ℝ) := by exact_mod_cast hc
  have hcard' : ((closed G s t D).card:ℝ) ≤ (hits b ω E).card := Nat.cast_le.mpr hcard
  have hu : ((closed G s t D).card:ℝ) ≤ 2*a := by
    linarith [(abs_sub_le_iff.mp hg).1,mul_le_mul_of_nonneg_left hc' hp,
      mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) (closed G s t D).card)]
  exact_mod_cast hu

end PathPrinting.Blocks.Thin
