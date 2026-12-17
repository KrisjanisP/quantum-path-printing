module

public import PathPrinting.Attempt
public import PathPrinting.Support

@[expose] public section
noncomputable section

namespace PathPrinting.Forest.Search
open SimpleGraph

private theorem retry_congr {X Y : Type*} (f g : X → Option Y) (k : ℕ)
    (ω ω' : ℕ → X) (h : ∀ r < k, f (ω' r) = g (ω r)) :
    retry f k ω' = retry g k ω := by
  induction k generalizing ω ω' with
  | zero => rfl
  | succ k ih =>
    simp only [retry]
    rw [h 0 (by omega)]
    split
    · apply ih
      intro r hr
      exact h (r+1) (by omega)
    · rfl

variable {V : Type} {G : SimpleGraph V} (Q : Search G)

theorem split_local (est : Q.Estimates) (ω : Q.Draws) (k : ℕ)
    (i : Q.Clock) (x y : V) :
    ∃ s : Finset Q.Test, s.card ≤ Q.b+2+k*5 ∧ (∀ t ∈ s, Q.At i t) ∧
      ∀ (est' : Q.Estimates) (ω' : Q.Draws),
        (∀ t ∈ s, est' t = est t) →
        (∀ r < k, ω' (i,Q.scaleAt est i x y,x,y) r =
          ω (i,Q.scaleAt est i x y,x,y) r) →
        Q.splitAt est' ω' k i x y = Q.splitAt est ω k i x y := by
  classical
  let j := Q.scaleAt est i x y
  let probes : Finset Q.Test := Finset.univ.image
    (fun z : Q.Scale => .inr (i,.inr (z,false,x,y)))
  have hp : probes.card ≤ Q.b+2 := by
    calc
      probes.card ≤ (Finset.univ : Finset Q.Scale).card := Finset.card_image_le
      _ = Q.b+2 := by simp [Scale]
  have hpa : ∀ t ∈ probes, Q.At i t := by
    intro t ht
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp ht
    rfl
  let R : ℕ → Finset Q.Test → Prop := fun r s =>
    ∀ est' : Q.Estimates, (∀ t ∈ s, est' t = est t) →
      Q.attempt est' i j x y (ω (i,j,x,y) r) =
        Q.attempt est i j x y (ω (i,j,x,y) r)
  have hex : ∀ r ∈ Finset.range k, ∃ t : Finset Q.Test,
      t.card ≤ 5 ∧ (∀ a ∈ t, Q.At i a) ∧ R r t := by
    intro r _
    exact Q.attempt_local est i j x y (ω (i,j,x,y) r)
  obtain ⟨u,hu,hua,hul⟩ := Forest.gather (Finset.range k) 5 (Q.At i) R hex
  have hu' : u.card ≤ k*5 := by simpa using hu
  refine ⟨probes ∪ u, ?_, ?_, ?_⟩
  · have hc := Finset.card_union_le probes u
    omega
  · intro t ht
    rcases Finset.mem_union.mp ht with ht | ht
    · exact hpa t ht
    · exact hua t ht
  · intro est' ω' he hw
    have hscale : Q.scaleAt est' i x y = j := by
      have hsig : (fun z => Q.signal est' i z false x y) =
          (fun z => Q.signal est i z false x y) := by
        funext z
        have heq := he (.inr (i,.inr (z,false,x,y)))
          (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨z,Finset.mem_univ _,rfl⟩))
        simp [signal, heq]
      simp only [scaleAt, hsig, j]
    have hchecks : ∀ r < k,
        Q.attempt est' i j x y (ω' (i,j,x,y) r) =
          Q.attempt est i j x y (ω (i,j,x,y) r) := by
      intro r hr
      have hwr := hw r hr
      change ω' (i,j,x,y) r = ω (i,j,x,y) r at hwr
      rw [hwr]
      obtain ⟨t,htu,htR⟩ := hul r (Finset.mem_range.mpr hr)
      exact htR est' (fun z hz => he z (Finset.mem_union_right _ (htu hz)))
    unfold splitAt
    rw [hscale]
    change retry (Q.attempt est' i j x y) k (ω' (i,j,x,y)) =
      retry (Q.attempt est i j x y) k (ω (i,j,x,y))
    exact retry_congr _ _ k _ _ hchecks

end PathPrinting.Forest.Search
