module

public import PathPrinting.ArborCountLabel

@[expose] public section
namespace PathPrinting.Forest.Search
open Dialogue Direction
variable {V : Type} {G : SimpleGraph V} (Q : Search G) {r L : ℕ} (U D n : ℕ) (i : Fin L)

abbrev TagCounts (r L n : ℕ) := Q.CountLabel r n (TagId r L)

def countConfirm (k b : Fin (2^r)) : Q.TagCounts r L n (RankReply r) :=
  Dialogue.bind (q := Q.countLabelMenu r n _) (Q.countLabelScan r n (i,.inr (.inr (k,b))))
    fun z => .stop (if z = none then some k else none)

def countCheckRank (k : Fin (2^r)) : Q.TagCounts r L n (RankReply r) :=
  Dialogue.bind (q := Q.countLabelMenu r n _) (Q.countLabelScan r n (i,.inr (.inl k)))
    fun z => match z with
    | none => .stop none
    | some b => Q.countConfirm n i k b

def countPosition (r : ℕ) : Q.TagCounts r L n (RankReply r) :=
  Dialogue.bind (q := Q.countLabelMenu r n _) (Q.countLabelScan r n (i,.inl ()))
    fun z => match z with
    | none => .stop none
    | some k =>
      if k.val*D^2 ≤ 16*1024^2*U^2 then Q.countCheckRank n i k else .stop none

def countList (j : Fin (r+1)) : List (Fin L) → Q.TagCounts r L n (Option (Code r L))
  | [] => .stop none
  | p :: l =>
    Dialogue.bind (q := Q.countLabelMenu r n _) (Q.countPosition U D n p r)
      fun z => match z with
      | none => countList j l
      | some k => .stop (some (toCode p j k))

def countCode (j : Fin (r+1)) (L : ℕ) := Q.countList U D n j (List.finRange L)

private theorem project_check (k : Fin (2^r)) :
    (Q.labelCounts (TagId r L) r n).project (Q.checkRank n i k) = Q.countCheckRank n i k := by
  rw [checkRank,countCheckRank,Decoder.project_bind,project_labelScan]
  congr 1
  funext o
  cases o with
  | none => rfl
  | some b =>
    dsimp only
    rw [confirmRank,countConfirm,Decoder.project_bind,project_labelScan]
    rfl

theorem project_position (r : ℕ) :
    (Q.labelCounts (TagId r L) r n).project (Q.positionScan U D n i r) =
      Q.countPosition U D n i r := by
  rw [positionScan,countPosition,Decoder.project_bind,project_labelScan]
  congr 1
  funext o
  cases o with
  | none => rfl
  | some k =>
    dsimp only
    rw [apply_ite (Decoder.project _),project_check]
    rfl

theorem project_code (j : Fin (r+1)) (L : ℕ) :
    (Q.labelCounts (TagId r L) r n).project (Q.codeScan U D n j L) = Q.countCode U D n j L := by
  unfold codeScan countCode
  generalize List.finRange L = xs
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rw [listScan,countList,Decoder.project_bind,project_position]
    congr 1
    funext o
    cases o
    · exact ih
    · rfl

end PathPrinting.Forest.Search

noncomputable section
namespace PathPrinting.Forest.Arbor
open Search Hash
variable {V I A : Type} [Fintype V] {a : ℕ} (b : Setup V) (c : V → ℕ) (u : Site V a)

def countPlan (D : I → Limit V → Focus V a) {n : ℕ}
    (t : (base b c u).CountLabel (names V) n I A) : Micro b c a A :=
  t.expand reserve (fun i => (labelOp b c u D i).votes n)
    ((base b c u).countLabelSlack (names V) n I)

theorem countPlan_eq (D : I → Limit V → Focus V a) {n : ℕ}
    (t : (base b c u).RScan (names V) n I A) :
    countPlan b c u D (((base b c u).labelCounts I (names V) n).project t) =
      readPlan b c u D t :=
  ((base b c u).labelCounts I (names V) n).project_expand reserve _ _
    (fun _ => Dialogue.votes_eq _ _) _ _ ((base b c u).countLabelSlack_eq _ _) t

def countLookup (k : Label V a) (n : ℕ) : Micro b c a (Option ℕ) :=
  let Q := base b c u
  countPlan b c u (fun i => focus b c u (Q.lookupShape b.f (tape b c u) k i))
    (Q.countLookupScan _ n)

def countTag (x y : V) (U B n : ℕ) : Micro b c a (Option (Label V a)) :=
  let Q := base b c u
  let j := widthExp (names V) (64*U)
  countPlan b c u (fun i => focus b c u (Q.forwardShape b.f x y (tape b c u) j i))
    (Q.countCode U B n j (tags V a))

theorem countLookup_eq (k : Label V a) (n : ℕ) :
    countLookup b c u k n = lookupWith b c u k n := by
  simp only [countLookup,lookupWith,← project_lookupScan,countPlan_eq]

theorem countTag_eq (x y : V) (U B n : ℕ) :
    countTag b c u x y U B n = tagWith b c u x y U B n := by
  simp only [countTag,tagWith,← project_code,countPlan_eq]

end PathPrinting.Forest.Arbor
