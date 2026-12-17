module

public import PathPrinting.RankScan
public import PathPrinting.LabelClock
public import PathPrinting.LabelFresh

@[expose] public section
noncomputable section
namespace PathPrinting.Dialogue

theorem Once.fee_eq {Ω A : Type} {q : Menu Ω} {S : q.Index → Prop}
    {t : Dialogue q A} (h : t.Once S) (extra : ∀ i, q.Answer i → ℕ)
    (hz : ∀ i, S i → ∀ v, extra i v = 0) (w : Ω) : t.fee extra w = t.work w := by
  induction t generalizing S with
  | stop => rfl
  | ask i next ih =>
    rw [fee,work,hz _ h.1,Nat.zero_add,ih _ (h.2 _) (fun j hj => hz j hj.1)]

end PathPrinting.Dialogue

namespace PathPrinting.Forest.Search

open Dialogue Hash Direction
variable {V I A : Type} [Fintype V] {G : SimpleGraph V} (Q : Search G)
  (r n : ℕ) (a : I)

def labelScan : Q.RScan r n I (RankReply r) :=
  (Q.beginLabel r n a).bind fun z => match z with
    | none => .stop none
    | some i => Q.rankScan r n a i

omit [Fintype V] in
theorem labelScan_once :
    (Q.labelScan r n a).Once (fun z => z.1 = a) := by
  rw [labelScan]
  apply (Q.beginLabel_once r n a).bind (T := fun z => ∃ j, z = (a,.inr j))
  · rintro (_|i)
    · trivial
    · exact Q.rankScan_once r n a i
  · rintro _ ⟨_,rfl⟩; rfl
  · rintro _ ⟨_,rfl⟩; rfl
  · rintro _ ⟨_,rfl⟩ ⟨_,h⟩; cases h

theorem labelScan_spec (e : Q.Reports I r) :
    unrank ((Q.labelScan r n a).eval e) = Q.result e a ∧
      (Q.labelScan r n a).fee (Q.labelSlack r n I) e = Q.readPrice n e a := by
  have h := (Q.beginLabel_once r n a).fee_eq (Q.labelSlack r n I)
    (by rintro _ ⟨_,rfl⟩ _; rfl) e
  rw [labelScan,eval_bind,fee_bind,h,beginLabel_work,beginLabel_eval,result,readPrice,
    response,memberAnswer]
  cases Schedule.first (fun t => e (a,.inl t)) (1/128) with
  | none => exact ⟨rfl,rfl⟩
  | some i =>
    have hh := Q.rankScan_spec r n a i e
    refine ⟨hh.1,?_⟩
    change prefixCost n (i.val+1) + (Q.rankScan r n a i).fee (Q.labelSlack r n I) e =
      memberWork r n i
    rw [hh.2]
    unfold prefixCost rankUnit memberWork
    ring

def lookupScan : Q.RScan r n Unit (Option ℕ) :=
  (Q.labelScan r n ()).bind fun o => .stop (unrank o)

omit [Fintype V] in
theorem lookupScan_once : (Q.lookupScan r n).Once (fun _ => True) :=
  (Q.labelScan_once r n ()).bind (T := fun _ => False) (fun _ => trivial)
    (fun _ _ => trivial) (fun _ _ => trivial) (fun _ _ h => h)

def labelPlan {r n : ℕ} (T : I → LabelTask V r) (t : Q.RScan r n I A) :=
  t.paying (Q.labelDraw T n) (Q.labelAllowed T n) (Q.labelSlack r n I)

theorem labelPlan_law [Fintype I] {r n : ℕ} (T : I → LabelTask V r)
    {t : Q.RScan r n I A} {S : Q.LabelSlot I r → Prop} (ht : t.Once S)
    {g : Q.Reports I r → A} {cost : Q.Reports I r → ℕ}
    (he : ∀ e, (t.eval e,t.fee (Q.labelSlack r n I) e) = (g e,cost e)) :
    (Q.labelPlan T t).law = Q.observedLabel T n g cost := by
  have h := ht.paying_law_of_eq (fun i => (Q.labelFresh T n i).1) (Q.labelSlack r n I)
    (Q.labelDraw T n) (Q.labelAllowed T n) (fun i => (Q.labelFresh T n i).2)
  refine h.trans ?_
  simp only [he]
  rfl

variable {r L : ℕ}

def directRead (δ : ℝ) (f : V ↪ Bits r) (τ : Fin L → Seed r) (b : Code r L) :=
  Q.labelPlan (Q.lookupTask f τ b) (Q.lookupScan r (Q.labelTrials Unit r δ))

theorem directRead_law (δ : ℝ) (f : V ↪ Bits r) (τ : Fin L → Seed r) (b : Code r L) :
    (Q.directRead δ f τ b).law = Q.readCall δ f τ b := by
  unfold directRead readCall
  apply Q.labelPlan_law _ (Q.lookupScan_once _ _)
  intro e
  rw [lookupScan,eval_bind,fee_bind,eval,fee,Nat.add_zero]
  exact Prod.ext (Q.labelScan_spec _ _ _ e).1 (Q.labelScan_spec _ _ _ e).2

end PathPrinting.Forest.Search
