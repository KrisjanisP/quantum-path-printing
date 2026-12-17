module

public import PathPrinting.QueryMenu
public import PathPrinting.ScanPool
public import PathPrinting.BillScan

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Search

open Dialogue
open scoped Classical
variable {V I : Type} [Fintype V] {G : SimpleGraph V} (Q : Search G)
  (r n : ℕ) (a : I) (i : Q.Clock)

abbrev RankReply (r : ℕ) := Option (Fin (2^r))

def unrank {r : ℕ} (u : RankReply r) : Option ℕ := u.map Fin.val

abbrev RScan (I : Type) (A : Type) := Dialogue (Q.labelMenu I r n) A

def rankUnit := n * Schedule.steps (4*Schedule.tick i) 11

/-- The sentinel is paid at the same price as a midpoint. If it
finds no member, reserve the unused depth of the search immediately. -/
def labelSlack (I : Type) : ∀ t : (Q.labelMenu I r n).Index,
    (Q.labelMenu I r n).Answer t → ℕ
  | (_, .inl _), _ => 0
  | (_, .inr (j,b)), v =>
    if b.val = 2^r ∧ ¬ (1/8 : ℝ) < v then r*Q.rankUnit n j else 0

def rankDown : ℕ → ℕ → Q.RScan r n I (RankReply r)
  | 0, lo => .stop (if h : lo < 2^r then some ⟨lo,h⟩ else none)
  | d+1, lo =>
    if h : lo + 2^d < 2^r then
      .ask (a,.inr (i,⟨lo + 2^d,Nat.lt_succ_of_lt h⟩)) fun v : ℝ =>
        if 1/8 < v then rankDown d lo else rankDown d (lo+2^d)
    else .stop none

def rankScan : Q.RScan r n I (RankReply r) :=
  .ask (a,.inr (i,Fin.last (2^r))) fun v : ℝ =>
    if 1/8 < v then Q.rankDown r n a i r 0 else .stop none

def interior (d lo : ℕ) (t : Q.LabelSlot I r) :=
  ∃ b : Fin (2^r+1), lo < b.val ∧ b.val < lo + 2^d ∧ t = (a,.inr (i,b))

private theorem halves {r d lo : ℕ} (h : lo + 2^(d+1) ≤ 2^r) :
    lo + 2^d < 2^r ∧ (lo + 2^d) + 2^d ≤ 2^r := by
  rw [pow_succ] at h
  have : 0 < 2^d := by positivity
  omega

omit [Fintype V] in
theorem rankDown_once (d lo : ℕ) (h : lo+2^d ≤ 2^r) :
    (Q.rankDown r n a i d lo).Once (Q.interior r a i d lo) := by
  induction d generalizing lo with
  | zero => trivial
  | succ d ih =>
    obtain ⟨hl,hr⟩ := halves h
    rw [rankDown,dite_eq_left hl]
    have hp : 0 < 2^d := by positivity
    refine ⟨⟨⟨lo+2^d,Nat.lt_succ_of_lt hl⟩,by simp [hp],by
      simp only [pow_succ]; omega,rfl⟩,fun v => ?_⟩
    dsimp only
    split
    · apply (ih lo hl.le).mono
      rintro _ ⟨b,hb,hb',rfl⟩
      refine ⟨⟨b,hb,by rw [pow_succ]; omega,rfl⟩,?_⟩
      intro he
      have he' := (Prod.mk.inj (Sum.inr.inj (Prod.mk.inj he).2)).2
      exact hb'.ne (congrArg Fin.val he')
    · apply (ih _ hr).mono
      rintro _ ⟨b,hb,hb',rfl⟩
      refine ⟨⟨b,by omega,by rw [pow_succ]; omega,rfl⟩,?_⟩
      intro he
      have he' := (Prod.mk.inj (Sum.inr.inj (Prod.mk.inj he).2)).2
      exact hb.ne' (congrArg Fin.val he')

omit [Fintype V] in
theorem rankScan_once :
    (Q.rankScan r n a i).Once (fun z => ∃ j, z = (a,.inr j)) := by
  refine ⟨⟨_,rfl⟩,fun v => ?_⟩
  dsimp only
  split
  · apply (Q.rankDown_once r n a i r 0 (by simp)).mono
    rintro _ ⟨b,_,hb,rfl⟩
    refine ⟨⟨_,rfl⟩,?_⟩
    intro he
    have he' := (Prod.mk.inj (Sum.inr.inj (Prod.mk.inj he).2)).2
    rw [Nat.zero_add] at hb
    exact hb.ne (congrArg Fin.val he')
  · trivial

omit [Fintype V] in
theorem rankDown_spec (d lo : ℕ) (h : lo+2^d ≤ 2^r) (e : Q.Reports I r) :
    unrank ((Q.rankDown r n a i d lo).eval e) =
        some (descend (tests (fun t => e (a,t)) i) d lo) ∧
      (Q.rankDown r n a i d lo).fee (Q.labelSlack r n I) e = d*Q.rankUnit n i := by
  induction d generalizing lo with
  | zero =>
    simp only [pow_zero] at h
    simp [rankDown,show lo < 2^r by omega,unrank,descend,eval,fee]
  | succ d ih =>
    obtain ⟨hl,hr⟩ := halves h
    rw [rankDown,dite_eq_left hl]
    let m : Fin (2^r+1) := ⟨lo+2^d,Nat.lt_succ_of_lt hl⟩
    let v := e (a,.inr (i,m))
    let t := if 1/8 < v then Q.rankDown r n a i d lo else Q.rankDown r n a i d (lo+2^d)
    change unrank (t.eval e) = _ ∧ Q.rankUnit n i +
      ((if lo+2^d = 2^r ∧ ¬ 1/8 < v then r*Q.rankUnit n i else 0) +
        t.fee (Q.labelSlack r n I) e) = _
    simp only [descend,tests,dite_eq_left hl.le,decide_eq_true_eq,hl.ne,false_and,ite_false,
      Nat.zero_add]
    rw [Nat.succ_mul, Nat.add_comm (d*_)]
    by_cases hv : 1/8 < v <;> simp only [t,v,m] at hv ⊢ <;> simp only [hv,↓reduceIte]
    · exact ⟨(ih lo hl.le).1,congrArg (Q.rankUnit n i + ·) (ih lo hl.le).2⟩
    · exact ⟨(ih _ hr).1,congrArg (Q.rankUnit n i + ·) (ih _ hr).2⟩

omit [Fintype V] in
theorem rankScan_spec (e : Q.Reports I r) :
    unrank ((Q.rankScan r n a i).eval e) =
        memberLabel (tests (fun t => e (a,t)) i) r ∧
      (Q.rankScan r n a i).fee (Q.labelSlack r n I) e = (r+1)*Q.rankUnit n i := by
  have hh := Q.rankDown_spec r n a i r 0 (by simp) e
  simp only [rankScan,eval,fee,labelMenu,memberLabel,tests,dite_eq_left (le_refl _),
    decide_eq_true_eq,labelSlack,Fin.val_last,true_and]
  rw [Nat.succ_mul,Nat.add_comm (r*_)]
  by_cases hv : 1/8 < e (a,.inr (i,Fin.last (2^r)))
  · simp only [Fin.last] at hv ⊢
    simp only [hv,not_true_eq_false,ite_false,ite_true,Nat.zero_add]
    exact ⟨hh.1,congrArg (Q.rankUnit n i + ·) hh.2⟩
  · simp only [Fin.last] at hv ⊢
    simp only [hv,not_false_eq_true,ite_true,ite_false]
    exact ⟨rfl,rfl⟩

end PathPrinting.Forest.Search
