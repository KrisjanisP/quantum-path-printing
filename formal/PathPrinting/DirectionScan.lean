module

public import PathPrinting.DirectLabel

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Search

open Dialogue Direction
variable {V : Type} [Fintype V] {G : SimpleGraph V} (Q : Search G)
  {r L : ℕ} (U D n : ℕ) (i : Fin L)

abbrev TagScan (r L n : ℕ) (A : Type) := Q.RScan r n (TagId r L) A

/-- Rank replies carry the range check, so a first bucket and the
excluded rank can be used as addresses even on a failed estimate. -/
def confirmRank (k b : Fin (2^r)) : Q.TagScan r L n (RankReply r) :=
  (Q.labelScan r n ((i,.inr (.inr (k,b))) : TagId r L)).bind fun z =>
    .stop (if z = none then some k else none)

def checkRank (k : Fin (2^r)) : Q.TagScan r L n (RankReply r) :=
  (Q.labelScan r n ((i,.inr (.inl k)) : TagId r L)).bind fun z =>
    match z with
    | none => .stop none
    | some b => Q.confirmRank n i k b

def positionScan (r : ℕ) : Q.TagScan r L n (RankReply r) :=
  (Q.labelScan r n ((i,.inl ()) : TagId r L)).bind fun z =>
    match z with
    | none => .stop none
    | some k =>
      if k.val*D^2 ≤ 16*1024^2*U^2 then Q.checkRank n i k else .stop none

def toCode (j : Fin (r+1)) (k : Fin (2^r)) : Code r L := ⟨i,j,k.val⟩

def listScan (j : Fin (r+1)) : List (Fin L) → Q.TagScan r L n (Option (Code r L))
  | [] => .stop none
  | p :: l => (Q.positionScan U D n p r).bind fun z =>
    match z with
    | none => listScan j l
    | some k => .stop (some (toCode p j k))

def codeScan (j : Fin (r+1)) (L : ℕ) := Q.listScan U D n j (List.finRange L)

omit [Fintype V]

theorem confirm_once (k b : Fin (2^r)) :
    (Q.confirmRank n i k b).Once (fun z => z.1 = (i,.inr (.inr (k,b)))) := by
  rw [confirmRank]
  apply (Q.labelScan_once _ _ _).bind (T := fun _ => False)
  · exact fun _ => trivial
  · exact fun _ h => h
  · exact fun _ h => h.elim
  · exact fun _ _ h => h

theorem checkRank_once (k : Fin (2^r)) :
    (Q.checkRank n i k).Once (fun z => ∃ c, z.1 = (i,.inr c)) := by
  rw [checkRank]
  apply (Q.labelScan_once (I := TagId r L) r n _).bind
    (T := fun z : Q.LabelSlot (TagId r L) r => ∃ b, z.1 = (i,.inr (.inr (k,b))))
  · rintro (_|b)
    · trivial
    · exact (Q.confirm_once n i k b).mono (fun _ h => ⟨_,h⟩)
  · exact fun _ h => ⟨_,h⟩
  · rintro _ ⟨_,h⟩; exact ⟨_,h⟩
  · rintro _ h ⟨_,h'⟩; cases h.symm.trans h'

theorem position_once (r : ℕ) :
    (Q.positionScan U D n i r).Once (fun z => z.1.1 = i) := by
  rw [positionScan]
  apply (Q.labelScan_once (I := TagId r L) r n _).bind
    (T := fun z : Q.LabelSlot (TagId r L) r => ∃ c, z.1 = (i,.inr c))
  · rintro (_|k)
    · trivial
    dsimp only
    split
    · exact Q.checkRank_once n i k
    · trivial
  · exact fun _ h => congrArg Prod.fst h
  · rintro _ ⟨_,h⟩; exact congrArg Prod.fst h
  · rintro _ h ⟨_,h'⟩; cases h.symm.trans h'

theorem listScan_once (j : Fin (r+1)) (l : List (Fin L)) (hl : l.Nodup) :
    (Q.listScan U D n j l).Once (fun z => z.1.1 ∈ l) := by
  induction l with
  | nil => trivial
  | cons p l ih =>
    obtain ⟨hp,hl⟩ := List.nodup_cons.mp hl
    rw [listScan]
    apply (Q.position_once U D n p r).bind (T := fun z : Q.LabelSlot (TagId r L) r => z.1.1 ∈ l)
    · rintro (_|k)
      · exact ih hl
      · trivial
    · exact fun _ h => List.mem_cons.mpr (.inl h)
    · exact fun _ h => List.mem_cons.mpr (.inr h)
    · exact fun _ h h' => hp (h ▸ h')

theorem codeScan_once (j : Fin (r+1)) (L : ℕ) :
    (Q.codeScan U D n j L).Once (fun _ => True) :=
  (Q.listScan_once U D n j (List.finRange L) (List.nodup_finRange L)).mono (fun _ _ => trivial)

end PathPrinting.Forest.Search
