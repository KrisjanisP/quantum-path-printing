module

public import PathPrinting.PortalLabel

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Portal
open SimpleGraph Finset

structure Arc (V X : Type) where
  src : V
  dst : V
  seed : Option X

/-- Trace predecessors, prepending each leg so the result is in replay order. -/
def trace {V X : Type} [DecidableEq V] (a : V) (t : Table V X) :
    ℕ → V → List (Arc V X) → List (Arc V X)
  | 0, _, acc => acc
  | k+1, v, acc =>
    if v = a then acc else trace a t k (t v).prev (⟨(t v).prev,v,(t v).seed⟩ :: acc)

/-- Replay emits the concatenation of the writes from the individual legs. -/
inductive Spells {V X : Type} (R : Replay V X) : List (Arc V X) → List V → Prop
  | nil : Spells R [] []
  | cons {u v z xs arcs ys} : Leg R u v z xs → Spells R arcs ys →
      Spells R (⟨u,v,z⟩ :: arcs) (xs ++ ys)

variable {V X : Type} [DecidableEq V] {G : SimpleGraph V} {a v : V} {H k : ℕ}
    {Z W : Finset V} {R : Replay V X} {t : Table V X}

theorem Safe.lift (h : Safe G a H Z W R t) (hv : v ∈ W) (hk : W.card ≤ k) :
    ∃ p : G.Walk a v, p.length = (t v).score ∧
      ∀ acc ys, Spells R acc ys → Spells R (trace a t k v acc) (p.support.tail ++ ys) := by
  suffices liftRank : ∀ (k : ℕ) (v : V), v ∈ W →
      (W.filter (fun u => (t u).score ≤ (t v).score)).card ≤ k →
      ∃ p : G.Walk a v, p.length = (t v).score ∧
        ∀ acc ys, Spells R acc ys → Spells R (trace a t k v acc) (p.support.tail ++ ys) by
    exact liftRank k v hv ((card_le_card (filter_subset _ _)).trans hk)
  intro fuel
  induction fuel with
  | zero =>
    intro v hv hk
    have hpos : 0 < (W.filter (fun u => (t u).score ≤ (t v).score)).card :=
      card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,le_rfl⟩⟩
    omega
  | succ k ih =>
    intro v hv hk
    by_cases ha : v = a
    · subst v
      refine ⟨Walk.nil,by simpa using h.source.symm,?_⟩
      intro acc ys hs
      simpa [trace] using hs
    · obtain ⟨hw,hlt,q,hq,hleg⟩ := h.prior v ha (h.settled v hv).2.1
      have hsub : W.filter (fun u => (t u).score ≤ (t (t v).prev).score) ⊆
          W.filter (fun u => (t u).score ≤ (t v).score) := by
        intro u hu
        obtain ⟨huW,huScore⟩ := mem_filter.mp hu
        exact mem_filter.mpr ⟨huW,huScore.trans hlt.le⟩
      have hstrict : W.filter (fun u => (t u).score ≤ (t (t v).prev).score) ⊂
          W.filter (fun u => (t u).score ≤ (t v).score) :=
        (ssubset_iff_of_subset hsub).mpr
          ⟨v,mem_filter.mpr ⟨hv,le_rfl⟩,fun hm => (not_le_of_gt hlt) (mem_filter.mp hm).2⟩
      have hprev : (W.filter (fun u => (t u).score ≤ (t (t v).prev).score)).card ≤ k :=
        Nat.le_of_lt_succ ((card_lt_card hstrict).trans_le hk)
      obtain ⟨p,hp,hspell⟩ := ih (t v).prev hw hprev
      refine ⟨p.append q,by rw [Walk.length_append,hp,hq],?_⟩
      intro acc ys hs
      rw [trace,ite_eq_right ha,Walk.tail_support_append,List.append_assoc]
      exact hspell _ _ (Spells.cons hleg hs)

theorem trace_length (a : V) (t : Table V X) (k : ℕ) (v : V) (acc : List (Arc V X)) :
    (trace a t k v acc).length ≤ k + acc.length := by
  induction k generalizing v acc with
  | zero => simp [trace]
  | succ k ih =>
    by_cases ha : v = a
    · simp [trace,ha]
    · rw [trace,ite_eq_right ha]
      exact (ih (t v).prev _).trans (by simp only [List.length_cons]; omega)

end PathPrinting.Blocks.Portal
