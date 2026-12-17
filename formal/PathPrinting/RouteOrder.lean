module

public import PathPrinting.Boundary

@[expose] public section

namespace PathPrinting.Forest

open SimpleGraph

variable {V : Type} {G : SimpleGraph V} {s t x y : V}

def Before (G : SimpleGraph V) (x y t : V) : Prop :=
  ∃ (l : G.Walk x y) (r : G.Walk y t), (l.append r).IsPath

theorem before_total (p : G.Walk s t) (hp : p.IsPath)
    (hx : x ∈ p.support) (hy : y ∈ p.support) :
    Before G x y t ∨ Before G y x t := by
  classical
  induction p with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at hx hy
    subst x
    subst y
    left
    exact ⟨Walk.nil, Walk.nil, by simp⟩
  | @cons a b c e q ih =>
    by_cases hxa : x = a
    · subst x
      left
      exact ⟨(Walk.cons e q).takeUntil y hy, (Walk.cons e q).dropUntil y hy,
        by simpa using hp⟩
    · by_cases hya : y = a
      · subst y
        right
        exact ⟨(Walk.cons e q).takeUntil x hx, (Walk.cons e q).dropUntil x hx,
          by simpa using hp⟩
      · apply ih (Walk.isPath_of_isSubwalk (q.isSubwalk_cons e) hp)
        · simpa [Walk.support_cons, hxa] using hx
        · simpa [Walk.support_cons, hya] using hy

theorem scan_mem (P : Sym2 V → Bool) (p : G.Walk s t) {u v : V}
    (h : scan P p = some (u,v)) : s(u,v) ∈ p.edges := by
  induction p with
  | nil => simp [scan] at h
  | @cons a b c e q ih =>
    rw [scan] at h
    split at h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      simp
    · have hq := ih h
      simp [hq]

end PathPrinting.Forest
