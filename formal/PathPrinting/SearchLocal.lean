module

public import PathPrinting.Footprint
public import PathPrinting.SplitLocal
public import PathPrinting.SearchCost

@[expose] public section
noncomputable section

namespace PathPrinting.Forest.Search
open SimpleGraph

variable {V : Type} [Fintype V] {G : SimpleGraph V} (Q : Search G)

theorem answer_local (est : Q.Estimates) (ω : Q.Draws) (k : ℕ)
    (i : Q.Clock) (hi : Q.stop est = some i) (x y : V) :
    ∃ (s : Finset Q.Test) (d : Finset Q.Row),
      s.card ≤ Q.followTests k ∧ d.card ≤ rounds V ∧
      (∀ t ∈ s, Q.At i t) ∧ (∀ r ∈ d, r.1 = i) ∧
      ∀ (est' : Q.Estimates) (ω' : Q.Draws),
        (∀ j ≤ i, est' (.inl (j,false)) = est (.inl (j,false))) →
        (∀ t ∈ s, est' t = est t) →
        (∀ r ∈ d, ∀ a < k, ω' r a = ω r a) →
        Q.answer est' ω' k x y = Q.answer est ω k x y := by
  classical
  obtain ⟨hs,ts,hsc,htc,hlocal⟩ :=
    Forest.bisect_local Q.P (Q.hit est i) (Q.splitAt est ω k i) (rounds V) x y
  let probes : Finset Q.Test := hs.image
    (fun z => .inr (i,.inl (none,z.1,z.2)))
  let rows : Finset Q.Row := ts.image
    (fun z => (i,Q.scaleAt est i z.1 z.2,z.1,z.2))
  let R : (V × V) → Finset Q.Test → Prop := fun z s =>
    ∀ (est' : Q.Estimates) (ω' : Q.Draws),
      (∀ t ∈ s, est' t = est t) →
      (∀ r < k, ω' (i,Q.scaleAt est i z.1 z.2,z.1,z.2) r =
        ω (i,Q.scaleAt est i z.1 z.2,z.1,z.2) r) →
      Q.splitAt est' ω' k i z.1 z.2 = Q.splitAt est ω k i z.1 z.2
  have hex : ∀ z ∈ ts, ∃ s : Finset Q.Test,
      s.card ≤ Q.b+2+k*5 ∧ (∀ t ∈ s, Q.At i t) ∧ R z s := by
    intro z _
    exact Q.split_local est ω k i z.1 z.2
  obtain ⟨u,hu,hua,hul⟩ := Forest.gather ts (Q.b+2+k*5) (Q.At i) R hex
  have hpc : probes.card ≤ 2*rounds V := (Finset.card_image_le).trans hsc
  have hur : u.card ≤ rounds V * (Q.b+2+k*5) :=
    hu.trans (Nat.mul_le_mul_right _ htc)
  have hrows : rows.card ≤ rounds V := (Finset.card_image_le).trans htc
  refine ⟨probes ∪ u, rows, ?_, hrows, ?_, ?_, ?_⟩
  · have hc := Finset.card_union_le probes u
    unfold followTests
    omega
  · intro t ht
    rcases Finset.mem_union.mp ht with ht | ht
    · obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp ht
      rfl
    · exact hua t ht
  · intro r hr
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hr
    rfl
  · intro est' ω' hprefix hest hdraw
    have hstop : Q.stop est' = some i := by
      exact Schedule.first_local (fun t => est (.inl t)) (fun t => est' (.inl t))
        (1/128) i hi hprefix
    have hbis := hlocal (Q.hit est' i) (Q.splitAt est' ω' k i) ?_ ?_
    · have hbi : bisect Q.P (Q.hit est' i) (fun _ => Q.splitAt est' ω' k i)
          (rounds V) x y =
        bisect Q.P (Q.hit est i) (fun _ => Q.splitAt est ω k i) (rounds V) x y := hbis
      simpa [answer, hstop, hi, rounds] using congrArg (fun z => some (i,z)) hbi
    · intro a b hab
      have heq := hest (.inr (i,.inl (none,a,b)))
        (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(a,b),hab,rfl⟩))
      simp [hit, present, heq]
    · intro a b hab
      obtain ⟨t,htu,htR⟩ := hul (a,b) hab
      apply htR est' ω'
      · intro z hz
        exact hest z (Finset.mem_union_right _ (htu hz))
      · intro r hr
        exact hdraw (i,Q.scaleAt est i a b,a,b)
          (Finset.mem_image.mpr ⟨(a,b),hab,rfl⟩) r hr

end PathPrinting.Forest.Search
