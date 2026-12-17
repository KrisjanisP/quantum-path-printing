module

public import PathPrinting.Counter

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.CutPlan

open SimpleGraph Finset
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} (Q : CutPlan G) (σ : Q.Seeds)

abbrev Node := Σ k : Fin (Q.m+1), ↥(Q.levelZones σ k)

lemma representative (i : Q.Node σ) :
    ∃ x ∈ Q.route.support, zone (Q.graph σ x i.1) x = i.2.val := by
  obtain ⟨x,hx,he⟩ := mem_image.mp i.2.property
  exact ⟨x,List.mem_toFinset.mp hx,he⟩

def nodes : Q.Entries σ (Q.Node σ) where
  level := Sigma.fst
  pin i := (Q.representative σ i).choose
  route i := (Q.representative σ i).choose_spec.1
  unique i j he hr := by
    obtain ⟨k,u⟩ := i
    obtain ⟨l,v⟩ := j
    dsimp at he
    subst l
    have hzone : zone (Q.graph σ ((Q.representative σ ⟨k,u⟩).choose) k)
        ((Q.representative σ ⟨k,u⟩).choose) =
        zone (Q.graph σ ((Q.representative σ ⟨k,v⟩).choose) k)
        ((Q.representative σ ⟨k,v⟩).choose) := by
      rw [← Q.graph_eq σ k hr, zone_congr hr]
    have huv : u = v := Subtype.ext
      ((Q.representative σ ⟨k,u⟩).choose_spec.2.symm.trans
        (hzone.trans (Q.representative σ ⟨k,v⟩).choose_spec.2))
    cases huv
    rfl

theorem nodes_complete : (Q.nodes σ).Complete := by
  intro k x hx
  let i : Q.Node σ := ⟨k, ⟨zone (Q.graph σ x k) x,
    mem_image.mpr ⟨x,List.mem_toFinset.mpr hx,rfl⟩⟩⟩
  refine ⟨i,rfl,?_⟩
  apply (mem_zone _ _ _).mp
  have h := (Q.representative σ i).choose_spec.2
  change zone (Q.graph σ ((Q.nodes σ).pin i) k) ((Q.nodes σ).pin i) =
    zone (Q.graph σ x k) x at h
  rw [← h]
  exact (mem_zone _ _ _).mpr Reachable.rfl

theorem fullCounter_le (hQ : Q.Valid) (hdec : ∀ i < Q.m, Q.h (i+1) ≤ Q.h i) :
    (Q.fullCounter σ : ℝ) ≤ Q.envelope σ := by
  rw [← (Q.nodes σ).complete_counter (Q.nodes_complete σ)]
  exact (Q.nodes σ).counter_le hQ hdec

end PathPrinting.Forest.CutPlan
