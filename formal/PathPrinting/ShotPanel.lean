module

public import PathPrinting.PortWinner
public import PathPrinting.PulsePacket
public import PathPrinting.FrameWidth

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open Paid Spool
open scoped GraphFlow

variable {V I : Type} {D : SimpleGraph V} {n K N : ℕ}

namespace Board

/-- At the vote boundary, discard the scores, comparison count and sorted
list. Keep each retained occurrence in its original position. -/
abbrev Voters (D : SimpleGraph V) (I : Type) (n K : ℕ) :=
  (Fin n → Option (Stamped D I)) × Fin (K+3)

def voters (K : ℕ) (z : (Fin n → Option (Stamped D I)) × (List ℕ × ℕ) × ℕ) :
    Voters D I n K :=
  (fun i => if i.val ∈ z.2.1.1 then z.1 i else none,
    ⟨min z.2.1.2 (K+2),by omega⟩)

variable [Fintype V] [Fintype I]

theorem draw_card (D : SimpleGraph V) (hv : Fintype.card V ≤ 2^N)
    (hi : Fintype.card I ≤ 2^N) : Fintype.card (Option (Stamped D I)) ≤ 2^(4*N+1) := by
  have he : Fintype.card D.edgeSet ≤ 2^(N+N) := by
    rw [pow_add]
    exact (Forest.edge_card_le D).trans (by rw [sq]; exact Nat.mul_le_mul hv hv)
  exact (card_option (card_prod he (card_prod hi hi))).trans
    (Nat.pow_le_pow_right (by decide) (by omega))

theorem voters_card (D : SimpleGraph V) (hv : Fintype.card V ≤ 2^N)
    (hi : Fintype.card I ≤ 2^N) (n K : ℕ) :
    Fintype.card (Voters D I n K) ≤ 2^(n*(4*N+1)+(K+2)) := by
  apply card_prod
  · rw [Fintype.card_fun,Fintype.card_fin,Nat.mul_comm n,pow_mul]
    exact Nat.pow_le_pow_left (draw_card D hv hi) n
  · rw [Fintype.card_fin]
    exact Nat.lt_two_pow_self

end Board

namespace Dial
variable [Fintype V] (C : Dial V) (D : SimpleGraph V) (x y : V) (R : Rules) (b : Batch)

theorem portRow_scale (F : Feed V I) (K n k fee : ℕ) :
    ∀ z ∈ (C.portRow D x y F K n k fee).support,
      z.1.2.1.2 ≤ K+2 ∧ 2*z.1.2.2 ≤ n*(n-1) := by
  intro z hz
  obtain ⟨⟨v,t⟩,_,hz⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
  obtain ⟨r,hr,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
  obtain ⟨⟨a,_⟩,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hr
  exact Board.retainCounts_bound _ k a

/-- This equality is unconditional on the sensor accuracy or slot numbering.
An excluded position acts like a missing draw, even when edges repeat. -/
theorem panel_light (F : Feed V I) :
    ((C.portRow D x y F b.K b.count (b.keep R) b.drawPrice).send (Board.voters b.K)).seq
      (fun z => (collect b.count
        (C.portVote D x y R (2^z.2.val) b (Finset.range b.count) z.1)).send (firstPass b.count)) =
      C.portLight D x y R b F := by
  rw [seq_send,portLight]
  apply Paid.seq_congr
  intro z j hz
  have hs : z.2.1.2 ≤ b.K+2 := (C.portRow_scale D x y F _ _ _ _ (z,j) hz).1
  congr 2
  funext i
  simp only [portVote,Board.voters,Board.decode,Finset.mem_range,i.isLt,↓reduceIte,
    List.mem_toFinset,Nat.min_eq_left hs]
  by_cases h : i.val ∈ z.2.1.1 <;> simp only [h,↓reduceIte]

end Dial
end PathPrinting.Electrical
