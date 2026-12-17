module

public import PathPrinting.LabelMap
public import PathPrinting.Tag
public import PathPrinting.Exit

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

open SimpleGraph Hash
variable {V : Type} [Fintype V] {r : ℕ}

def zone (K : SimpleGraph V) (x : V) : Finset V := by
  classical
  exact Finset.univ.filter (K.Reachable x)

@[simp] lemma mem_zone (K : SimpleGraph V) (x z : V) : z ∈ zone K x ↔ K.Reachable x z := by
  classical
  simp [zone]

def far (K : SimpleGraph V) (x u v : V) : Finset V := by
  classical
  exact if K.Reachable x u ∧ K.Adj u v then zone (K.deleteEdges {s(u,v)}) v else ∅

lemma far_sub (K : SimpleGraph V) (x u v : V) : far K x u v ⊆ zone K x := by
  classical
  unfold far
  split
  · rename_i h
    intro z hz
    exact (mem_zone _ _ _).mpr ((h.1.trans h.2.reachable).trans
      (((mem_zone _ _ _).mp hz).mono (K.deleteEdges_le _)))
  exact Finset.empty_subset _

lemma far_of_member (K : SimpleGraph V) (x u v z : V) (hz : z ∈ far K x u v) :
    K.Reachable x u ∧ K.Adj u v ∧ (K.deleteEdges {s(u,v)}).Reachable v z := by
  classical
  unfold far at hz
  split at hz
  · rename_i h
    exact ⟨h.1,h.2,(mem_zone _ _ _).mp hz⟩
  · simp at hz

def region (f : V ↪ Bits r) (c : V → ℕ) (K : SimpleGraph V) (x u v : V) : Direction r :=
  { V := (zone K x).map f
    F := (far K x u v).map f
    c := extendWeight f c
    rank := ranks r }

lemma region_masses (f : V ↪ Bits r) (c : V → ℕ) (K : SimpleGraph V) (x u v : V) :
    (region f c K x u v).volume = ∑ z ∈ zone K x, c z ∧
      (region f c K x u v).forward = ∑ z ∈ far K x u v, c z :=
  ⟨map_mass _ _ _,map_mass _ _ _⟩

theorem region_valid (f : V ↪ Bits (Direction.width (Fintype.card V)))
    (c : V → ℕ) (hc : ∀ v, 1 ≤ c v) (hw : ∑ v, c v ≤ 2*(Fintype.card V)^2)
    (hn : 17 ≤ Nat.clog 2 (Fintype.card V)) (K : SimpleGraph V) (x u v : V) :
    (region f c K x u v).Valid := by
  refine ⟨by unfold Direction.width; omega, Finset.map_subset_map.mpr (far_sub _ _ _ _),?_,?_⟩
  · intro y hy
    obtain ⟨z,_,rfl⟩ := Finset.mem_map.mp hy
    change 0 < extendWeight f c (f z)
    rw [extendWeight_apply]
    exact hc z
  rw [(region_masses _ _ _ _ _ _).1]
  apply Direction.room_of_mass _ hn _ (le_trans _ hw)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)

lemma zone_congr {K : SimpleGraph V} {x y : V} (h : K.Reachable x y) :
    zone K x = zone K y := by
  ext z
  simp only [mem_zone]
  exact ⟨fun hz => h.symm.trans hz,fun hz => h.trans hz⟩

lemma region_congr (f : V ↪ Bits r) (c : V → ℕ) {K : SimpleGraph V} {x y : V}
    (h : K.Reachable x y) (u v : V) :
    region f c K x u v = region f c K y u v := by
  classical
  have hr : K.Reachable x u ↔ K.Reachable y u := ⟨fun hx => h.symm.trans hx,fun hy => h.trans hy⟩
  simp only [region,zone_congr h,far,hr]

end PathPrinting.Forest
