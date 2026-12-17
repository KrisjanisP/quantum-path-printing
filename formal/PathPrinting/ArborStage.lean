module

public import PathPrinting.ArborWire
public import PathPrinting.ArborLabel

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor
open Search Hash

structure Focus (V : Type) [Fintype V] (a : ℕ) where
  trim : Extra V a
  pin : V
  test : TargetData V (names V)

variable {V I A : Type} [Fintype V] {a : ℕ} (b : Setup V) (G : SimpleGraph V)
  (c : V → ℕ) (u : Site V a)

abbrev Limit (V : Type) [Fintype V] := Fin (2^names V+1)

def MatchesTask (D : Limit V → Focus V a) (q : LabelTask V (names V)) : Prop :=
  ∀ j, field b G u (D j).trim = q.F ∧ (D j).pin = q.pin ∧
    goal b c (D j).test = below q.label q.target j

def focus {q : LabelTask V (names V)} (h : (base b c u).TaskShape b.f q)
    (j : Limit V) : Focus V a :=
  ⟨match h.skip with
    | none => .unchanged
    | some e => .skip e, q.pin,(h.menu j).data⟩

theorem focus_goal {q : LabelTask V (names V)} (h : (base b c u).TaskShape b.f q) (j : Limit V) :
    goal b c (focus b c u h j).test = below q.label q.target j := by
  have he := (h.menu j).data_test c b.f
  rw [h.menu_labels] at he
  ext x
  change TargetData.test c b.f (h.menu j).data x = true ↔ _
  rw [he]
  exact h.menu_iff j x

def labelOp (D : I → Limit V → Focus V a) :
    (base b c u).LabelSlot I (names V) → Micro b c a Bool
  | (_, .inl t) => issue (.pin u .unchanged u.x (none,none) t)
  | (z, .inr (i,j)) =>
      let d := D z j
      issue (.pin u d.trim d.pin d.test (i,true))

theorem labelOp_eq (D : I → Limit V → Focus V a) (T : I → LabelTask V (names V))
    (h : ∀ i, MatchesTask b G c u (D i) (T i)) (s : (base b c u).LabelSlot I (names V)) :
    let Q := small b G c u none
    (labelOp b c u D s).serve (pay G) =
      ticket (binaryPMF (Q.labelMean T s) (Q.label_range T s)) (Q.slotPrice 1 s.2) := by
  intro Q
  rcases s with ⟨z,t | ⟨i,j⟩⟩
  · refine (issue_eq G (.pin u .unchanged u.x (none,none) t : Op b c a)).trans ?_
    simp only [observe,blank_goal,Search.slotPrice,one_mul]
    rfl
  · let d := D z j
    refine (issue_eq G (.pin u d.trim d.pin d.test (i,true) : Op b c a)).trans ?_
    obtain ⟨hF,hx,hT⟩ := h z j
    let read := fun (F : SimpleGraph V) (x : V) (g : Set V) => ticket (binaryPMF
      (ComponentTest.prob (Q.one F x) Q.H g (i,true)) (ComponentTest.prob_range _ _ _ _))
      (Schedule.steps (4*Schedule.tick i) 11)
    have he : read (field b G u d.trim) d.pin (goal b c d.test) =
        read (T z).F (T z).pin (below (T z).label (T z).target j) := by
      dsimp only [d]
      rw [hF,hx,hT]
    refine he.trans ?_
    simp only [Search.slotPrice,one_mul]
    rfl

def readPlan (D : I → Limit V → Focus V a) {n : ℕ}
    (t : (base b c u).RScan (names V) n I A) : Micro b c a A :=
  t.expand reserve (fun i => (labelOp b c u D i).ballot n)
    ((base b c u).labelSlack (names V) n I)

theorem readPlan_eq (D : I → Limit V → Focus V a) (T : I → LabelTask V (names V))
    (h : ∀ i, MatchesTask b G c u (D i) (T i)) {n : ℕ}
    (t : (base b c u).RScan (names V) n I A) :
    (readPlan b c u D t).serve (pay G) = ((small b G c u none).paperPlan T t).law := by
  let Q := small b G c u none
  refine Dialogue.serve_expand (q := Q.plain.labelMenu I (names V) n) (r := panel b c a)
    (pay G) reserve (fun i => (labelOp b c u D i).ballot n) (Q.plain.labelSlack _ n _)
    (Q.labelDraw T n) (Q.plainAllowed T n) (reserve_eq G) ?_ t
  intro i
  refine (Dialogue.serve_ballot (pay G) (labelOp b c u D i) n
    (p := Q.labelMean T i) (hp := Q.label_range T i) (w := Q.slotPrice 1 i.2)
    (labelOp_eq b G c u D T h i)).trans ?_
  erw [← Q.slotPrice_mul n i.2]
  rcases i with ⟨_,_ | ⟨_,_⟩⟩ <;> rfl

end PathPrinting.Forest.Arbor
