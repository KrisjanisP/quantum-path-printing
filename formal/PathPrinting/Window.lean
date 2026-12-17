module

public import PathPrinting.Exit
public import Mathlib.Combinatorics.SimpleGraph.Walk.Subwalks
public import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp

@[expose] public section

namespace PathPrinting.Forest

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {s t x y : V}

noncomputable def window (q : G.Walk s t) (v : V) (H : ℕ) : Finset (Sym2 V) := by
  classical
  exact if hv : v ∈ q.support then
    ((q.takeUntil v hv).edges.reverse.take H).toFinset ∪
      ((q.dropUntil v hv).edges.take H).toFinset
  else ∅

theorem window_card (q : G.Walk s t) (v : V) (H : ℕ) :
    (window q v H).card ≤ 2 * H := by
  classical
  unfold window
  split
  · calc
      _ ≤ ((q.takeUntil v ‹_›).edges.reverse.take H).toFinset.card +
          ((q.dropUntil v ‹_›).edges.take H).toFinset.card := Finset.card_union_le _ _
      _ ≤ H + H := by
        apply Nat.add_le_add <;> (exact le_trans (List.toFinset_card_le _) (List.length_take_le _ _))
      _ = 2 * H := by omega
  · simp

theorem in_window (hG : G.IsAcyclic) (q : G.Walk s t) (hq : q.IsPath)
    (p : G.Walk x y) (hp : p.IsSubwalk q) (v : V) (hv : v ∈ p.support)
    (H : ℕ) (hl : p.length ≤ H) : ∀ e ∈ p.edges, e ∈ window q v H := by
  classical
  have helper (a b : List (Sym2 V)) (ha : a.length ≤ H) :
      ∀ e ∈ a, e ∈ (a ++ b).take H := by
    intro e he
    rw [List.take_append, List.take_of_length_le ha]
    exact List.mem_append_left _ he
  have hqv : v ∈ q.support := hp.support_subset hv
  obtain ⟨l, r, heq⟩ := hp
  let a := p.takeUntil v hv
  let b := p.dropUntil v hv
  have hsplit : q = (l.append a).append (b.append r) := by
    rw [heq, ← p.take_spec hv]
    simp only [Walk.append_assoc, a, b]
  have hleft : (l.append a).IsSubwalk q :=
    ⟨Walk.nil, b.append r, by simpa using hsplit⟩
  have hright : (b.append r).IsSubwalk q :=
    ⟨l.append a, Walk.nil, by simpa using hsplit⟩
  have heql : q.takeUntil v hqv = l.append a :=
    Subtype.mk.inj (hG.subsingleton_path s v |>.elim
      ⟨_, Walk.isPath_of_isSubwalk (q.isSubwalk_takeUntil hqv) hq⟩
      ⟨_, Walk.isPath_of_isSubwalk hleft hq⟩)
  have heqr : q.dropUntil v hqv = b.append r :=
    Subtype.mk.inj (hG.subsingleton_path v t |>.elim
      ⟨_, Walk.isPath_of_isSubwalk (q.isSubwalk_dropUntil hqv) hq⟩
      ⟨_, Walk.isPath_of_isSubwalk hright hq⟩)
  have ha : a.edges.reverse.length ≤ H := by
    simpa [a] using (p.length_takeUntil_le_length hv).trans hl
  have hb : b.edges.length ≤ H := by
    simpa [b] using (p.length_dropUntil_le_length hv).trans hl
  intro e he
  have he' : e ∈ a.edges ∨ e ∈ b.edges := by
    have : e ∈ (a.append b).edges := by simpa [a, b] using he
    simpa only [Walk.edges_append, List.mem_append] using this
  unfold window
  simp only [dite_eq_left hqv, Finset.mem_union, List.mem_toFinset]
  rcases he' with he' | he'
  · left
    rw [heql, Walk.edges_append, List.reverse_append]
    exact helper _ _ ha e (by simpa using he')
  · right
    rw [heqr, Walk.edges_append]
    exact helper _ _ hb e he'

end PathPrinting.Forest
