module

public import PathPrinting.CoreDegree

@[expose] public section
namespace PathPrinting.Blocks
open SimpleGraph

variable {V : Type*} [Fintype V] {H : SimpleGraph V} {K : Set V}

attribute [local instance] Classical.propDecidable

/-- A nontrivial simple path whose only kept vertices are its endpoints. -/
def Segment (K : Set V) {a b : V} (p : H.Walk a b) : Prop :=
  p.IsPath ∧ a ≠ b ∧ a ∈ K ∧ b ∈ K ∧ ∀ z ∈ p.support, z ∈ K → z = a ∨ z = b

theorem next_eq_of_degree_le_two {x y z w : V} (hd : H.degree y ≤ 2)
    (hyx : H.Adj y x) (hyz : H.Adj y z) (hyw : H.Adj y w)
    (hxz : x ≠ z) (hxw : x ≠ w) : z = w := by
  classical
  by_contra hzw
  let S : Finset V := insert x (insert z {w})
  have hS : S ⊆ H.neighborFinset y := by
    intro v hv
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact (mem_neighborFinset _ _ _).mpr hyx
    · exact (mem_neighborFinset _ _ _).mpr hyz
    · exact (mem_neighborFinset _ _ _).mpr hyw
  have hcard : S.card = 3 := by
    have hx : x ∉ (insert z {w} : Finset V) := by simp [hxz, hxw]
    have hz : z ∉ ({w} : Finset V) := by simp [hzw]
    dsimp only [S]
    rw [Finset.card_insert_of_notMem hx, Finset.card_insert_of_notMem hz,
      Finset.card_singleton]
  have hle := Finset.card_le_card hS
  rw [hcard, card_neighborFinset_eq_degree] at hle
  omega

-- Each tail avoids the previous vertex and stops at its first kept vertex.
theorem forced_tails (hk : ∀ v, v ∉ K → H.degree v ≤ 2)
    {x y b c : V} {p : H.Walk y b} {q : H.Walk y c}
    (hxy : H.Adj x y) (hp : p.IsPath) (hq : q.IsPath)
    (hxp : x ∉ p.support) (hxq : x ∉ q.support) (hb : b ∈ K) (hc : c ∈ K)
    (hpK : ∀ v ∈ p.support, v ∈ K → v = b)
    (hqK : ∀ v ∈ q.support, v ∈ K → v = c) : p.support = q.support := by
  induction p generalizing x c with
  | nil =>
    have hn := hq.nil_iff_eq.mpr (hqK _ q.start_mem_support hb)
    exact (Walk.nil_iff_support_eq.mp hn).symm
  | @cons y z b hyz p ih =>
    obtain ⟨hp', hyp⟩ := (Walk.cons_isPath_iff hyz p).mp hp
    have hy : y ∉ K := by
      intro hy
      have he : y = b := hpK y (Walk.start_mem_support _) hy
      apply hyp
      rw [he]
      exact p.end_mem_support
    cases q with
    | nil => exact (hy hc).elim
    | @cons _ w _ hyw q =>
      have hxz : x ≠ z := fun h => hxp (List.mem_cons_of_mem _ (h ▸ p.start_mem_support))
      have hxw : x ≠ w := fun h => hxq (List.mem_cons_of_mem _ (h ▸ q.start_mem_support))
      have he := next_eq_of_degree_le_two (hk y hy) hxy.symm hyz hyw hxz hxw
      subst w
      obtain ⟨hq', hyq⟩ := (Walk.cons_isPath_iff hyw q).mp hq
      have hs := ih hyz hp' hq' hyp hyq hb hc
        (fun v hv => hpK v (List.mem_cons_of_mem _ hv))
        (fun v hv => hqK v (List.mem_cons_of_mem _ hv))
      exact congrArg (List.cons y) hs

/-- The first step determines the path through vertices of degree at most two. -/
theorem Segment.forced (hk : ∀ v, v ∉ K → H.degree v ≤ 2)
    {a b c : V} {p : H.Walk a b} {q : H.Walk a c}
    (hp : Segment K p) (hq : Segment K q) (hs : p.snd = q.snd) :
    p.support = q.support := by
  obtain ⟨hp, hab, _, hb, hpK⟩ := hp
  obtain ⟨hq, hac, _, hc, hqK⟩ := hq
  cases p with
  | nil => exact (hab rfl).elim
  | @cons a y b hay p =>
    cases q with
    | nil => exact (hac rfl).elim
    | @cons _ z _ haz q =>
      have hyz : y = z := by simpa only [Walk.snd_cons] using hs
      subst z
      obtain ⟨hp', hap⟩ := (Walk.cons_isPath_iff hay p).mp hp
      obtain ⟨hq', haq⟩ := (Walk.cons_isPath_iff haz q).mp hq
      apply congrArg (List.cons a)
      refine forced_tails hk hay hp' hq' hap haq hb hc ?_ ?_
      · intro v hv hvK
        exact (hpK v (List.mem_cons_of_mem _ hv) hvK).resolve_left (fun h => hap (h ▸ hv))
      · intro v hv hvK
        exact (hqK v (List.mem_cons_of_mem _ hv) hvK).resolve_left (fun h => haq (h ▸ hv))

end PathPrinting.Blocks
