module

public import PathPrinting.CallTable

@[expose] public section
namespace PathPrinting.Forest.CutPlan.Entries

open SimpleGraph
variable {V I : Type} {G : SimpleGraph V} {Q : CutPlan G} {σ : Q.Seeds} {r L : ℕ}

structure Lineage (E : Q.Entries σ I) (s : I → Stack r L)
    (tag : I → Option (Direction.Code r L)) (par : I → Option I) : Prop where
  depth : ∀ i, (E.level i).val = (s i).length
  root : ∀ i, par i = none ↔ s i = []
  step : ∀ i v, par i = some v →
    (E.net v).Reachable (E.pin v) (E.pin i) ∧ ∃ rem, s i = ⟨rem,tag v⟩ :: s v

private def seek (s : I → Stack r L) (tag : I → Option (Direction.Code r L))
    (par : I → Option I) : ℕ → I → Option I
  | 0, _ => none
  | n+1, i => (par i).bind fun v =>
      if (s v).isEmpty || (tag v).isSome then some v else seek s tag par n v

theorem Lineage.pointers {E : Q.Entries σ I} {s : I → Stack r L}
    {tag : I → Option (Direction.Code r L)} {par : I → Option I}
    (h : E.Lineage s tag par) :
    ∃ p : I → Option I,
      E.Links par p (fun i => (p i).isNone || (tag i).isSome) ∧
      (∀ i, p i = none ↔ s i = []) ∧
      ∀ i v, p i = some v → (E.level v).val = latest (s i) := by
  classical
  let p i := seek s tag par (s i).length i
  have inv : ∀ i, (p i = none ↔ s i = []) ∧
      p i = (par i).bind (fun v => if (p v).isNone || (tag v).isSome then some v else p v) ∧
      ∀ v, p i = some v → (E.level v).val = latest (s i) := by
    intro i
    induction hn : (s i).length using Nat.strong_induction_on generalizing i with
    | ind n ih =>
      cases hp : par i with
      | none =>
        have hs := (h.root i).mp hp
        simp [p, hs, seek]
      | some u =>
        obtain ⟨hr,rem,hs⟩ := h.step i u hp
        have hlen : (s u).length < n := by rw [← hn, hs]; simp
        have hu := ih (s u).length hlen u rfl
        have hpi : p i = if (s u).isEmpty || (tag u).isSome then some u else p u := by
          simp [p, hs, seek, hp]
        have hsne : s i ≠ [] := by rw [hs]; simp
        have hcode : (p u).isNone = (s u).isEmpty := by
          cases hpu : p u with
          | none =>
            have hs0 := hu.1.mp hpu
            simp [hs0]
          | some w =>
            have hs0 : s u ≠ [] := by
              intro hh
              have := hu.1.mpr hh
              rw [hpu] at this
              contradiction
            cases hs1 : s u with
            | nil => exact (hs0 hs1).elim
            | cons a b => simp
        refine ⟨?_, ?_, ?_⟩
        · rw [hpi]
          by_cases hc : (s u).isEmpty || (tag u).isSome
          · simp [hc, hsne]
          · have hnot : p u ≠ none := by
              intro hp0
              have hs0 := hu.1.mp hp0
              simp [hs0] at hc
            simp [hc, hsne, hnot]
        · simpa only [hp, Option.bind_some, hcode] using hpi
        · intro v hv
          rw [hpi] at hv
          cases hsu : s u with
          | nil =>
            simp [hsu] at hv
            subst v
            rw [h.depth, hsu, hs]
            cases ht : tag u <;> simp [latest, hsu]
          | cons z zs =>
            cases ht : tag u with
            | none =>
              have hv' : p u = some v := by simpa [hsu, ht] using hv
              simpa [hs, latest, ht] using hu.2.2 v hv'
            | some a =>
              have huv : u = v := by simpa [hsu, ht] using hv
              subst v
              simp [hs, latest, ht, h.depth]
  refine ⟨p, ⟨?_, fun i => (inv i).2.1⟩, fun i => (inv i).1, ?_⟩
  · intro i v hp
    obtain ⟨hr,rem,hs⟩ := h.step i v hp
    exact ⟨by rw [h.depth, h.depth, hs]; simp, hr⟩
  · exact fun i v hv => (inv i).2.2 v hv

end PathPrinting.Forest.CutPlan.Entries
