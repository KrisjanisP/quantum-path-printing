module

public import PathPrinting.WireCut
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section
noncomputable section

namespace PathPrinting.Forest

open SimpleGraph GraphFlow
open scoped PathPrinting.GraphFlow

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {x y : V}

def Balanced (p : G.Walk x y) (e : Sym2 V) : Prop :=
  ∃ i : ℕ, i < p.length ∧ stepEdge p i = e ∧ 4*i ≤ 3*p.length ∧
    4*(p.length-(i+1)) ≤ 3*p.length

noncomputable def middle (p : G.Walk x y) : Finset G.edgeSet := by
  classical
  exact Finset.univ.filter fun e => Balanced p e.val

theorem middle_card (p : G.Walk x y) (hp : p.length = G.dist x y) :
    p.length ≤ 2*(middle p).card := by
  classical
  let I := Finset.Ico (p.length/4) (p.length-p.length/4)
  have hi (i : I) : i.val < p.length := by
    have h := (Finset.mem_Ico.mp i.property).2
    omega
  let f : I → ↥(middle p) := fun i =>
    ⟨⟨stepEdge p i.val, (SimpleGraph.mem_edgeSet G).2 (p.adj_getVert_succ (hi i))⟩, by
      simp only [middle, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨i.val, hi i, rfl, ?_, ?_⟩
      · have h := (Finset.mem_Ico.mp i.property).2
        omega
      · have h := (Finset.mem_Ico.mp i.property).1
        omega⟩
  have hinj : Function.Injective f := by
    intro i j h
    apply Subtype.ext
    have he : stepEdge p i.val = stepEdge p j.val :=
      congrArg (fun e : ↥(middle p) => e.val.val) h
    exact (same_step p p hp hp (hi i) (hi j) he).1
  have hc := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_coe, Fintype.card_coe] at hc
  dsimp [I] at hc
  rw [Nat.card_Ico] at hc
  omega

theorem middle_step (p : G.Walk x y) (e : G.edgeSet) (he : e ∈ middle p) :
    e.val ∈ p.edges ∧ Balanced p e.val := by
  classical
  have hb : Balanced p e.val := (Finset.mem_filter.mp he).2
  refine ⟨?_, hb⟩
  obtain ⟨i, hi, hie, _, _⟩ := hb
  have hi' : i < p.edges.length := by simpa using hi
  have h := List.getElem_mem hi'
  rw [p.getElem_edges hi'] at h
  change stepEdge p i ∈ p.edges at h
  rw [hie] at h
  exact h

end PathPrinting.Forest
