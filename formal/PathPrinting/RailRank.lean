module

public import PathPrinting.RailCell

@[expose] public section
noncomputable section
namespace PathPrinting.Hidden.Rail
open Parity

variable {r q b n : ℕ} {u v : Point r q n} {x : Board r q b}

/-- Take the union over boards before numbering the incident directions.
The same numbering applies to the all-odd reference runs. -/
def directions (b : ℕ) (u : Point r q n) : Finset (Fin (widthAt u)) := by
  classical
  exact Finset.univ.filter fun i =>
    ∃ (x : Board r q b) (v : Point r q n), (graph x).Adj u v ∧ tag u v = i.val

def dir (h : (graph x).Adj u v) : ↥(directions b u) := by
  classical
  exact ⟨⟨tag u v,tag_lt _ _⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,v,h,rfl⟩⟩

theorem dir_onto (x : Board r q b) (u : Point r q n) :
    Function.Surjective (fun v : (graph x).neighborSet u => dir v.property) := by
  classical
  intro d
  have hd := d.property
  unfold directions at hd
  obtain ⟨y,z,hy,he⟩ := (Finset.mem_filter.mp hd).2
  obtain ⟨v,hv,ht⟩ := transfer x hy
  exact ⟨⟨_,hv⟩,Subtype.ext (Fin.ext (ht.trans he))⟩

def count (b : ℕ) (u : Point r q n) := Fintype.card ↥(directions b u)

theorem count_le (b : ℕ) (u : Point r q n) : count b u ≤ widthAt u := by
  simpa only [count,Fintype.card_fin] using
    Fintype.card_le_of_injective (fun d : ↥(directions b u) => d.val) Subtype.val_injective

def rank (b : ℕ) (u v : Point r q n) : ℕ :=
  let t : Fin (widthAt u) := ⟨tag u v,tag_lt u v⟩
  if h : t ∈ directions b u then (Fintype.equivFin _ (⟨t,h⟩ : ↥(directions b u))).val else 0

def direction (b : ℕ) (u : Point r q n) (k : ℕ) : ℕ :=
  if h : k < count b u then ((Fintype.equivFin ↥(directions b u)).symm ⟨k,h⟩).val.val
  else 0

theorem rank_eq (h : (graph x).Adj u v) :
    rank b u v = (Fintype.equivFin _ (dir h)).val := by
  unfold rank
  dsimp only
  have ht : (⟨tag u v,tag_lt _ _⟩ : Fin (widthAt u)) ∈ directions b u := (dir h).property
  rw [dite_eq_left ht]
  rfl

theorem rank_lt (h : (graph x).Adj u v) : rank b u v < count b u := by
  rw [rank_eq h]
  exact Fin.isLt _

theorem direction_rank (h : (graph x).Adj u v) : direction b u (rank b u v) = tag u v := by
  rw [rank_eq h,direction,dite_eq_left (show (Fintype.equivFin _ (dir h)).val < count b u
    from Fin.isLt _)]
  change ((Fintype.equivFin _).symm (Fintype.equivFin _ (dir h))).val.val = _
  rw [Equiv.symm_apply_apply]
  rfl

end PathPrinting.Hidden.Rail
