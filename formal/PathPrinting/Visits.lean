module

public import PathPrinting.Counter

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.CutPlan

open SimpleGraph

variable {V : Type} [Fintype V] {G : SimpleGraph V} (Q : CutPlan G)
  (σ : Q.Seeds) {x y : V}

def key (a : ℕ × V) := (a.1, zone (Q.graph σ a.2 a.1) a.2)

structure Visits (k : ℕ) (p : G.Walk x y) (ts : List (ℕ × V)) : Prop where
  inside : ∀ a ∈ ts, k ≤ a.1 ∧ a.1 ≤ Q.m ∧ a.2 ∈ p.support
  nodup : (ts.map (Q.key σ)).Nodup
  covers : ∀ j, k ≤ j → j ≤ Q.m → ∀ z ∈ p.support,
    ∃ a ∈ ts, a.1 = j ∧ (Q.graph σ z j).Reachable z a.2

variable {Q σ} {ts : List (ℕ × V)}

def Visits.entries (h : Q.Visits σ 0 Q.route ts) : Q.Entries σ (Fin ts.length) where
  level i := ⟨(ts.get i).1, by have := (h.inside _ (List.get_mem ts i)).2.1; omega⟩
  pin i := (ts.get i).2
  route i := (h.inside _ (List.get_mem ts i)).2.2
  unique i j he hr := by
    have he' : (ts.get i).1 = (ts.get j).1 := congrArg Fin.val he
    have hz : zone (Q.graph σ (ts.get i).2 (ts.get i).1) (ts.get i).2 =
        zone (Q.graph σ (ts.get j).2 (ts.get j).1) (ts.get j).2 := by
      rw [← he', ← Q.graph_eq σ _ hr, zone_congr hr]
    have hk : Q.key σ (ts.get i) = Q.key σ (ts.get j) := by
      exact Prod.ext he' hz
    have hinj := List.nodup_iff_injective_get.mp h.nodup
    have hh := hinj (show (ts.map (Q.key σ)).get ⟨i.val, by simp⟩ =
        (ts.map (Q.key σ)).get ⟨j.val, by simp⟩ by simpa using hk)
    have hv : i.val = j.val := congrArg (fun z : Fin (ts.map (Q.key σ)).length => z.val) hh
    exact Fin.ext hv

theorem Visits.complete (h : Q.Visits σ 0 Q.route ts) : h.entries.Complete := by
  intro k z hz
  obtain ⟨a, ha, he, hr⟩ := h.covers k (Nat.zero_le _) (Nat.le_of_lt_succ k.isLt) z hz
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp ha
  refine ⟨i, ?_, ?_⟩
  · apply Fin.ext
    change (ts.get i).1 = k.val
    rw [hi]
    exact he
  · change (Q.graph σ z k).Reachable z (ts.get i).2
    rw [hi]
    exact hr

theorem Visits.counter (h : Q.Visits σ 0 Q.route ts) :
    (ts.map (fun a => Q.H a.1)).sum = Q.fullCounter σ := by
  rw [← h.entries.complete_counter h.complete]
  unfold Entries.counter
  rw [← Fin.sum_ofFn]
  congr 1
  simpa [Visits.entries] using (List.ofFn_getElem_eq_map ts (fun a => Q.H a.1)).symm

end PathPrinting.Forest.CutPlan
