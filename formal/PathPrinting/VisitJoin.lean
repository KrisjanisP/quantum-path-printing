module

public import PathPrinting.Visits
public import PathPrinting.Divide
public import PathPrinting.Machine

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.CutPlan

open SimpleGraph

variable {V : Type} [Fintype V] {G : SimpleGraph V} {Q : CutPlan G}
  {σ : Q.Seeds} {x y u v : V} {ts us : List (ℕ × V)} {k : ℕ}

theorem Visits.join {l : G.Walk x u} {r : G.Walk v y}
    (hl : Q.Visits σ k l ts) (hr : Q.Visits σ k r us) (e : G.Adj u v)
    (hsep : ∀ a ∈ l.support, ∀ b ∈ r.support,
      ¬ (Q.graph σ a k).Reachable a b) :
    Q.Visits σ k (l.append (Walk.cons e r)) (ts ++ us) := by
  constructor
  · intro a ha
    rw [List.mem_append] at ha
    rw [split_support, List.mem_append]
    rcases ha with ha | ha
    · obtain ⟨h1,h2,h3⟩ := hl.inside a ha
      exact ⟨h1,h2,Or.inl h3⟩
    · obtain ⟨h1,h2,h3⟩ := hr.inside a ha
      exact ⟨h1,h2,Or.inr h3⟩
  · rw [List.map_append, List.nodup_append]
    refine ⟨hl.nodup, hr.nodup, ?_⟩
    intro A hA B hB he
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hA
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hB
    have hz : zone (Q.graph σ a.2 a.1) a.2 = zone (Q.graph σ b.2 b.1) b.2 :=
      congrArg Prod.snd he
    have hab : (Q.graph σ a.2 a.1).Reachable a.2 b.2 := by
      apply (mem_zone _ _ _).mp
      rw [hz]
      exact (mem_zone _ _ _).mpr Reachable.rfl
    exact hsep a.2 (hl.inside a ha).2.2 b.2 (hr.inside b hb).2.2
      (hab.mono (Q.graph_anti σ a.2 (hl.inside a ha).1))
  · intro j hj hjm z hz
    rw [split_support, List.mem_append] at hz
    rcases hz with hz | hz
    · obtain ⟨a,ha,he,hreach⟩ := hl.covers j hj hjm z hz
      exact ⟨a,List.mem_append_left _ ha,he,hreach⟩
    · obtain ⟨a,ha,he,hreach⟩ := hr.covers j hj hjm z hz
      exact ⟨a,List.mem_append_right _ ha,he,hreach⟩

theorem Visits.enter {p : G.Walk x y} (h : Q.Visits σ (k+1) p ts)
    (hi : k ≤ Q.m) (hp : Q.Interval σ k p) :
    Q.Visits σ k p ((k,x)::ts) := by
  constructor
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨le_rfl,hi,p.start_mem_support⟩
    · obtain ⟨h1,h2,h3⟩ := h.inside a ha
      exact ⟨by omega,h2,h3⟩
  · rw [List.map_cons, List.nodup_cons]
    refine ⟨?_,h.nodup⟩
    intro hm
    obtain ⟨a,ha,he⟩ := List.mem_map.mp hm
    have hl := congrArg Prod.fst he
    have hb := (h.inside a ha).1
    change a.1 = k at hl
    omega
  · intro j hj hjm z hz
    by_cases he : j = k
    · subst j
      refine ⟨(k,x),by simp,rfl,?_⟩
      have hxz := ((hp.support z).mp hz).2
      rw [← Q.graph_eq σ k hxz]
      exact hxz.symm
    · obtain ⟨a,ha,hae,har⟩ := h.covers j (by omega) hjm z hz
      exact ⟨a,List.mem_cons_of_mem _ ha,hae,har⟩

theorem visits_nil (Q : CutPlan G) (σ : Q.Seeds) (p : G.Walk x y) :
    Q.Visits σ (Q.m+1) p [] := by
  constructor
  · simp
  · simp
  · intro j hj hjm
    omega

end PathPrinting.Forest.CutPlan
