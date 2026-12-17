module

public import PathPrinting.DirectionQueries
public import PathPrinting.ArborTags

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Search

open Dialogue Hash Direction Confidence MeasureTheory

variable {V : Type} [Fintype V] {F : SimpleGraph V} (Q : Search F)

def plain : Search (⊤ : SimpleGraph V) := ⟨Q.root,Q.c,Q.b,Q.K,fun _ => false⟩

omit [Fintype V] in
private theorem plain_price {I : Type} {r : ℕ} (n : ℕ)
    (i : (Q.plain.labelMenu I r n).Index) :
    (Q.plain.labelMenu I r n).price i = (Q.labelMenu I r n).price i := by
  rcases i with ⟨a, j | ⟨j,k⟩⟩ <;> rfl

theorem plainAllowed {I : Type} {r : ℕ} (T : I → LabelTask V r) (n : ℕ)
    (i : (Q.plain.labelMenu I r n).Index) :
    WalkDraw V _ (Q.labelDraw T n i) ((Q.plain.labelMenu I r n).price i) := by
  rw [Q.plain_price n i]
  exact Q.labelAllowed T n i

def paperPlan {I A : Type} {r n : ℕ} (T : I → LabelTask V r)
    (t : Q.plain.RScan r n I A) :=
  t.paying (q := Q.plain.labelMenu I r n) (P := WalkDraw V)
    (Q.labelDraw T n) (Q.plainAllowed T n) (Q.plain.labelSlack r n I)

theorem paperPlan_law {I A : Type} [Fintype I] {r n : ℕ} (T : I → LabelTask V r)
    {t : Q.plain.RScan r n I A} {S : Q.plain.LabelSlot I r → Prop} (ht : t.Once S)
    {g : Q.Reports I r → A} {cost : Q.Reports I r → ℕ}
    (he : ∀ e, (t.eval e,t.fee (Q.plain.labelSlack r n I) e) = (g e,cost e)) :
    (Q.paperPlan T t).law = Q.observedLabel T n g cost := by
  have hf (i : (Q.plain.labelMenu I r n).Index) :
      Fresh (WalkDraw V) (Q.plain.labelMenu I r n)
        ((Q.labelLaw T).map (takeSlots n)).toPMF (Q.labelDisplay I r n) i := by
    obtain ⟨X,p,put,reply,ok,hl,hi,ho⟩ := (Q.labelFresh T n i).1
    refine ⟨X,p,put,reply,?_,hl,hi,ho⟩
    rw [Q.plain_price n i]
    exact ok
  have h := ht.paying_law_of_eq hf (Q.plain.labelSlack r n I)
    (Q.labelDraw T n) (Q.plainAllowed T n) (fun i => (Q.labelFresh T n i).2)
  exact h.trans (congrArg (fun fn => ((Q.labelLaw T).map (takeSlots n)).toPMF.map fn)
    (funext fun d => he (Q.labelDisplay I r n d)))

omit [Fintype V] in
private theorem plain_readPrice {I : Type} {r : ℕ} (n : ℕ) (e : Q.Reports I r) (a : I) :
    Q.plain.readPrice n e a = Q.readPrice n e a := by
  have h : Q.plain.response e a = Q.response e a := rfl
  unfold readPrice
  rw [h]
  cases Q.response e a with
  | none => rfl
  | some z => rcases z with ⟨i,k⟩; rfl

theorem plain_read {r L : ℕ} (δ : ℝ) (f : V ↪ Hash.Bits r)
    (τ : Fin L → Hash.Seed r) (b : Direction.Code r L) :
    (Q.paperPlan (Q.lookupTask f τ b)
      (Q.plain.lookupScan r (Q.plain.labelTrials Unit r δ))).law = Q.readCall δ f τ b := by
  unfold readCall
  apply Q.paperPlan_law _ (Q.plain.lookupScan_once _ _)
  intro e
  rw [lookupScan,eval_bind,fee_bind,eval,fee,Nat.add_zero]
  exact Prod.ext (Q.plain.labelScan_spec _ _ _ e).1
    ((Q.plain.labelScan_spec _ _ _ e).2.trans (Q.plain_readPrice _ e ()))

omit [Fintype V] in
private theorem plain_billedAsk {r L : ℕ} (n : ℕ) (a : TagId r L)
    (e : Q.Reports (TagId r L) r) :
    Q.plain.billedAsk n a e = Q.billedAsk n a e :=
  Prod.ext rfl (Q.plain_readPrice n e a)

omit [Fintype V] in
private theorem plain_billedBucket {r L : ℕ} (n : ℕ) (i : Fin L) (k : ℕ)
    (e : Q.Reports (TagId r L) r) :
    Q.plain.billedBucket n i k e = Q.billedBucket n i k e := by
  simp only [billedBucket, Q.plain_billedAsk]

omit [Fintype V] in
private theorem plain_billedOther {r L : ℕ} (n : ℕ) (i : Fin L) (k b : ℕ)
    (e : Q.Reports (TagId r L) r) :
    Q.plain.billedOther n i k b e = Q.billedOther n i k b e := by
  simp only [billedOther, Q.plain_billedAsk]

omit [Fintype V] in
private theorem plain_billedPosition {r L : ℕ} (j : Fin (r+1)) (U B n : ℕ) (i : Fin L)
    (e : Q.Reports (TagId r L) r) :
    Q.plain.billedPosition j U B n i e = Q.billedPosition j U B n i e := by
  simp only [billedPosition, billBind, Q.plain_billedAsk]
  cases (Q.billedAsk n (i,.inl ()) e).1 with
  | none => rfl
  | some k =>
    by_cases hk : k*B^2 ≤ 16*1024^2*U^2
    · simp only [ite_eq_left hk, billBind, Q.plain_billedBucket]
      cases (Q.billedBucket n i k e).1 with
      | none => rfl
      | some b => simp only [Q.plain_billedOther]
    · simp only [ite_eq_right hk]

omit [Fintype V] in
private theorem plain_codeBill {r L : ℕ} (j : Fin (r+1)) (U B n : ℕ)
    (e : Q.Reports (TagId r L) r) :
    Q.plain.codeBill j U B n e = Q.codeBill j U B n e := by
  suffices h : ∀ l : List (Fin L), Q.plain.billedList j U B n l e = Q.billedList j U B n l e by
    exact congrArg Prod.snd (h (List.finRange L))
  intro l
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [billedList, billBind, Q.plain_billedPosition]
    cases (Q.billedPosition j U B n i e).1 <;> simp only [ih]

theorem plain_forward {r L : ℕ} (δ : ℝ) (f : V ↪ Hash.Bits r)
    (τ : Fin L → Hash.Seed r) (u v : V) (U B : ℕ) :
    let j := Hash.widthExp r (64*U)
    let n := Q.plain.labelTrials (TagId r L) r δ
    (Q.paperPlan (Q.forwardTask f u v τ j) (Q.plain.codeScan U B n j L)).law =
      Q.forwardCall δ f τ u v U B := by
  unfold forwardCall
  apply Q.paperPlan_law _ (Q.plain.codeScan_once _ _ _ _ _)
  intro e
  exact (Q.plain.codeScan_spec _ _ _ _ e).trans (Prod.ext rfl (Q.plain_codeBill _ _ _ _ e))

end PathPrinting.Forest.Search
