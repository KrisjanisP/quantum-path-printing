module

public import PathPrinting.DirectionScan
public import PathPrinting.RankPool

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Search

open Dialogue Direction
open scoped Classical
variable {V I : Type} [Fintype V] {G : SimpleGraph V} (Q : Search G)
  {r L : ℕ} (U D n : ℕ)

def labelSize (r : ℕ) := 2*(Q.K+1)+1 + Fintype.card (Option Q.Clock) * (2*2^r+1)

def confirmSize (r : ℕ) := Q.labelSize r + Fintype.card (RankReply r)*1
def checkSize (r : ℕ) := Q.labelSize r + Fintype.card (RankReply r)*Q.confirmSize r
def positionSize (r : ℕ) := Q.labelSize r + Fintype.card (RankReply r)*Q.checkSize r
def codeSize (r l : ℕ) := 1 + l*(Q.positionSize r + 2^r)

omit [Fintype V]

theorem labelScan_size (r : ℕ) (a : I) (F : ∀ t, Finset ((Q.labelMenu I r n).Answer t)) :
    FitsSize F (Q.labelScan r n a) (Q.labelSize r) := by
  rw [labelScan,labelSize]
  apply (Q.beginLabel_size r n a F).finite_bind
  rintro (_|i)
  · exact (FitsSize.stop F _).mono (by omega)
  · exact Q.rankScan_size r n a i F

theorem lookup_size (r : ℕ) (F : ∀ t, Finset ((Q.labelMenu Unit r n).Answer t)) :
    FitsSize F (Q.lookupScan r n) (Q.confirmSize r) :=
  (Q.labelScan_size n r () F).finite_bind fun _ => FitsSize.stop F _

variable (F : ∀ t, Finset ((Q.labelMenu (TagId r L) r n).Answer t)) (i : Fin L)

theorem confirm_size (k b : Fin (2^r)) :
    FitsSize F (Q.confirmRank n i k b) (Q.confirmSize r) := by
  rw [confirmRank,confirmSize]
  apply (Q.labelScan_size n r _ F).finite_bind
  exact fun _ => FitsSize.stop F _

theorem checkRank_size (k : Fin (2^r)) :
    FitsSize F (Q.checkRank n i k) (Q.checkSize r) := by
  rw [checkRank,checkSize]
  apply (Q.labelScan_size n r _ F).finite_bind
  rintro (_|b)
  · apply (FitsSize.stop F _).mono
    unfold confirmSize labelSize
    omega
  · exact Q.confirm_size n F i k b

theorem position_size :
    FitsSize F (Q.positionScan U D n i r) (Q.positionSize r) := by
  have hl : 1 ≤ Q.checkSize r := by unfold checkSize labelSize; omega
  rw [positionScan,positionSize]
  apply (Q.labelScan_size n r _ F).finite_bind
  rintro (_|k)
  · exact (FitsSize.stop F _).mono hl
  dsimp only
  split
  · exact Q.checkRank_size n F i k
  · exact (FitsSize.stop F _).mono hl

/-- Every failed position has exactly the same remaining list, regardless
of which replies led to rejection. The position itself adds at most
`2^r` distinct success leaves, despite the unbounded `Code.index` type. -/
theorem listScan_size (j : Fin (r+1)) (l : List (Fin L)) :
    FitsSize F (Q.listScan U D n j l) (Q.codeSize r l.length) := by
  induction l with
  | nil => simpa [listScan,codeSize] using FitsSize.stop F (none : Option (Code r L))
  | cons p l ih =>
    obtain ⟨W,hw,ht⟩ := ih
    let done := fun k : Fin (2^r) =>
      (Dialogue.stop (some (toCode p j k)) : Q.TagScan r L n (Option (Code r L)))
    let T := W ∪ Finset.univ.image done
    have hc : T.card ≤ Q.codeSize r l.length + 2^r := by
      apply (Finset.card_union_le _ _).trans
      exact Nat.add_le_add hw (Finset.card_image_le.trans (by simp))
    rw [listScan]
    apply FitsSize.mono (N := Q.positionSize r + T.card)
    · apply (Q.position_size U D n F p).bind (W := T)
      rintro (_|k)
      · exact ht.mono Finset.subset_union_left
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩)
    · unfold codeSize at *
      rw [List.length_cons,Nat.succ_mul]
      omega

theorem codeScan_size (j : Fin (r+1)) :
    FitsSize F (Q.codeScan U D n j L) (Q.codeSize r L) := by
  simpa only [codeScan,List.length_finRange] using Q.listScan_size U D n F j (List.finRange L)

end PathPrinting.Forest.Search
