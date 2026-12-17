module

public import PathPrinting.Machine
public import PathPrinting.Guarded

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.CutPlan

open SimpleGraph

variable {V : Type} [Fintype V] {G : SimpleGraph V} {Q : CutPlan G}
  {σ : Q.Seeds} {r L : ℕ}

abbrev Row (V : Type) (r L : ℕ) := Stack r L × V

def project (a : Row V r L) := (a.1.length, a.2)

structure Journal (σ : Q.Seeds) (rows : List (Row V r L)) : Prop where
  inside : ∀ a ∈ rows, a.1.length ≤ Q.m ∧ a.2 ∈ Q.route.support
  nodup : ((rows.map project).map (Q.key σ)).Nodup

theorem journal_of_prefix {rows : List (Row V r L)} {ts : List (ℕ × V)}
    (hv : Q.Visits σ 0 Q.route ts) (hp : rows.map project <+: ts) : Journal σ rows := by
  constructor
  · intro a ha
    have hm : project a ∈ ts := hp.subset (List.mem_map.mpr ⟨a,ha,rfl⟩)
    exact (hv.inside _ hm).2
  · obtain ⟨tail, ht⟩ := hp
    have hn := hv.nodup
    rw [← ht, List.map_append] at hn
    exact hn.of_append_left

variable {rows : List (Row V r L)}

def Journal.entries (h : Journal σ rows) : Q.Entries σ (Fin rows.length) where
  level i := ⟨(rows.get i).1.length, by
    have hb := (h.inside _ (List.get_mem rows i)).1
    omega⟩
  pin i := (rows.get i).2
  route i := (h.inside _ (List.get_mem rows i)).2
  unique i j he hr := by
    have he' : (rows.get i).1.length = (rows.get j).1.length := congrArg Fin.val he
    have hz : zone (Q.graph σ (rows.get i).2 (rows.get i).1.length) (rows.get i).2 =
        zone (Q.graph σ (rows.get j).2 (rows.get j).1.length) (rows.get j).2 := by
      rw [← he', ← Q.graph_eq σ _ hr, zone_congr hr]
    have hk : Q.key σ (project (rows.get i)) = Q.key σ (project (rows.get j)) :=
      Prod.ext he' hz
    have hinj := List.nodup_iff_injective_get.mp h.nodup
    have hh := hinj
      (show ((rows.map project).map (Q.key σ)).get ⟨i.val, by simp⟩ =
        ((rows.map project).map (Q.key σ)).get ⟨j.val, by simp⟩ by simpa using hk)
    have hv : i.val = j.val :=
      congrArg (fun z : Fin ((rows.map project).map (Q.key σ)).length => z.val) hh
    exact Fin.ext hv

theorem Journal.counter (h : Journal σ rows) :
    h.entries.counter = Calls.charge Q (rows.map project) := by
  unfold Entries.counter Calls.charge
  rw [← Fin.sum_ofFn]
  congr 1
  simpa [Journal.entries, project, List.map_map, Function.comp_def] using
    (List.ofFn_getElem_eq_map rows (fun a => Q.H a.1.length))

end PathPrinting.Forest.CutPlan
