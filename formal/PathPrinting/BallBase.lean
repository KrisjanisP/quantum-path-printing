module

public import PathPrinting.BallRadii

@[expose] public section
noncomputable section
namespace PathPrinting.Balls
open SimpleGraph GraphFlow
open scoped GraphFlow

variable {V : Type*} [Fintype V]

def expand (G : SimpleGraph V) (S : Finset V) : Finset V := by
  classical
  exact S ∪ Finset.univ.filter (fun v => ∃ u ∈ S, G.Adj u v)

theorem expand_vertices (G : SimpleGraph V) (x : V) (r : ℕ) :
    expand G (vertices G x r) = vertices G x (r+1) := by
  classical
  ext v
  simp only [expand, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
    mem_vertices]
  constructor
  · rintro (h | ⟨u, hu, huv⟩)
    · exact h.mono (by omega)
    · have he : near G u 1 v := ⟨huv.reachable, by simpa using G.dist_le huv.toWalk⟩
      exact hu.trans he
  · intro h
    obtain ⟨p, hp⟩ := h.1.exists_walk_length_eq_dist
    induction p using Walk.concatRec with
    | Hnil =>
      left
      exact ⟨Reachable.rfl, by simp⟩
    | Hconcat p ha ih =>
      right
      refine ⟨_, ⟨p.reachable, ?_⟩, ha⟩
      have hd := G.dist_le p
      simp only [Walk.length_concat] at hp
      have hh := h.2
      omega

open Classical in
def explore (G : SimpleGraph V) (limit : ℕ) (fits : V → Prop) (x : V) :
    ℕ → Option (Finset V)
  | 0 => if 1 ≤ limit then some {x} else none
  | r+1 =>
    match explore G limit fits x r with
    | none => none
    | some S => if (∀ z ∈ S, fits z) ∧ (expand G S).card ≤ limit
      then some (expand G S) else none

theorem vertices_zero (G : SimpleGraph V) (x : V) :
    vertices G x 0 = {x} := by
  classical
  ext v
  simp only [mem_vertices, Finset.mem_singleton, near]
  constructor
  · rintro ⟨h, hd⟩
    exact (h.dist_eq_zero_iff).mp (Nat.eq_zero_of_le_zero hd) |>.symm
  · intro h
    subst v
    exact ⟨Reachable.rfl, by simp⟩

theorem explore_spec (G : SimpleGraph V) (limit : ℕ) (fits : V → Prop)
    (x : V) (r : ℕ) (S : Finset V) :
    explore G limit fits x r = some S →
      S = vertices G x r ∧ S.card ≤ limit := by
  classical
  induction r generalizing S with
  | zero =>
    simp only [explore]
    split
    · intro he
      cases he
      simp_all [vertices_zero]
    · simp
  | succ r ih =>
    simp only [explore]
    split
    · simp
    · rename_i T ht
      split
      · rename_i hc
        intro he
        have hs := ih T ht
        cases he
        exact ⟨by rw [hs.1, expand_vertices], hc.2⟩
      · simp

theorem explore_complete (G : SimpleGraph V) (limit : ℕ) (fits : V → Prop)
    (x : V) (r : ℕ) :
    (vertices G x r).card ≤ limit →
    (∀ z, near G x r z → fits z) →
    explore G limit fits x r = some (vertices G x r) := by
  classical
  induction r with
  | zero =>
    intro hc hf
    rw [vertices_zero] at hc ⊢
    simp only [Finset.card_singleton] at hc
    simp [explore, hc]
  | succ r ih =>
    intro hc hf
    have hsub : vertices G x r ⊆ vertices G x (r+1) := by
      intro z hz
      exact (mem_vertices _ _ _ _).mpr (((mem_vertices _ _ _ _).mp hz).mono (by omega))
    have hp : ∀ z, near G x r z → fits z := by
      intro z hz
      exact hf z (hz.mono (by omega))
    have he := ih ((Finset.card_le_card hsub).trans hc) hp
    simp only [explore, he]
    rw [ite_eq_left]
    · rw [expand_vertices]
    · exact ⟨by simpa only [mem_vertices] using hp, by rwa [expand_vertices]⟩

end PathPrinting.Balls
