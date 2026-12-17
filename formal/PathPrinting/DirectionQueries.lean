module

public import PathPrinting.DirectionScan

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Search

open Dialogue Hash Direction
variable {V : Type} [Fintype V] {G : SimpleGraph V} (Q : Search G)
  {r L : ℕ} (U D n : ℕ) (i : Fin L) (j : Fin (r+1))

def visited {A : Type} (t : Q.TagScan r L n A) (e : Q.Reports (TagId r L) r) :=
  (t.eval e,t.fee (Q.labelSlack r n (TagId r L)) e)

theorem confirm_spec (k b : Fin (2^r)) (e : Q.Reports (TagId r L) r) :
    Q.visited n (Q.confirmRank n i k b) e =
      (if (Q.billedOther n i k.val b.val e).1 = none then some k else none,
        (Q.billedOther n i k.val b.val e).2) := by
  have h := Q.labelScan_spec r n ((i,.inr (.inr (k,b))) : TagId r L) e
  rw [visited,confirmRank,eval_bind,fee_bind,eval,fee,Nat.add_zero,h.2]
  simp only [billedOther,dite_eq_left k.isLt,dite_eq_left b.isLt,Fin.eta,billedAsk,← h.1]
  cases (Q.labelScan r n ((i,.inr (.inr (k,b))) : TagId r L)).eval e <;> rfl

theorem checkRank_spec (k : Fin (2^r)) (e : Q.Reports (TagId r L) r) :
    Q.visited n (Q.checkRank n i k) e =
      Q.billBind (Q.billedBucket n i k.val) (fun ob =>
        match ob with
        | none => fun _ => (none,0)
        | some b => fun d =>
          (if (Q.billedOther n i k.val b d).1 = none then some k else none,
           (Q.billedOther n i k.val b d).2)) e := by
  have h := Q.labelScan_spec r n ((i,.inr (.inl k)) : TagId r L) e
  rw [visited,checkRank,eval_bind,fee_bind,h.2]
  simp only [billBind,billedBucket,dite_eq_left k.isLt,Fin.eta,billedAsk,← h.1]
  cases (Q.labelScan r n ((i,.inr (.inl k)) : TagId r L)).eval e with
  | none => rfl
  | some b =>
    have hc := Q.confirm_spec n i k b e
    exact congrArg (fun z => (z.1,Q.readPrice n e (i,.inr (.inl k)) + z.2)) hc

theorem position_spec (e : Q.Reports (TagId r L) r) :
    (((Q.positionScan U D n i r).eval e).map (toCode i j),
      (Q.positionScan U D n i r).fee (Q.labelSlack r n (TagId r L)) e) =
        Q.billedPosition j U D n i e := by
  have h := Q.labelScan_spec r n ((i,.inl ()) : TagId r L) e
  rw [positionScan,eval_bind,fee_bind,h.2]
  simp only [billedPosition,billBind,billedAsk,← h.1]
  cases (Q.labelScan r n ((i,.inl ()) : TagId r L)).eval e with
  | none => rfl
  | some k =>
    by_cases hk : k.val*D^2 ≤ 16*1024^2*U^2
    · simp only [unrank,Option.map_some,hk,↓reduceIte,billBind]
      have hb := Q.checkRank_spec n i k e
      have hv := congrArg Prod.fst hb
      have hw := congrArg Prod.snd hb
      simp only [visited,billBind] at hv hw
      rw [hv,hw]
      cases (Q.billedBucket n i k.val e).1 with
      | none => rfl
      | some b =>
        by_cases he : (Q.billedOther n i k.val b e).1 = none <;>
          simp only [he,↓reduceIte] <;> rfl
    · simp only [unrank,Option.map_some,hk,↓reduceIte]
      rfl

theorem listScan_spec (l : List (Fin L)) (e : Q.Reports (TagId r L) r) :
    Q.visited n (Q.listScan U D n j l) e = Q.billedList j U D n l e := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [visited,listScan,eval_bind,fee_bind,billedList,billBind,← position_spec]
    cases (Q.positionScan U D n p r).eval e with
    | none =>
      let c := (Q.positionScan U D n p r).fee (Q.labelSlack r n (TagId r L)) e
      exact congrArg (fun z => (z.1,c + z.2)) ih
    | some k => rfl

theorem codeScan_spec (e : Q.Reports (TagId r L) r) :
    Q.visited n (Q.codeScan U D n j L) e =
      (encode j U D (Q.replies e),Q.codeBill j U D n e) := by
  rw [codeScan,listScan_spec]
  exact Prod.ext (Q.billedList_result j U D n (List.finRange L) e) rfl

def directCode (δ : ℝ) (f : V ↪ Bits r) (τ : Fin L → Seed r) (u v : V) (U D : ℕ) :=
  let j := widthExp r (64*U)
  let n := Q.labelTrials (TagId r L) r δ
  Q.labelPlan (Q.tagTask f u v τ j) (Q.codeScan U D n j L)

theorem directCode_law (δ : ℝ) (f : V ↪ Bits r) (τ : Fin L → Seed r) (u v : V) (U D : ℕ) :
    (Q.directCode δ f τ u v U D).law = Q.codeCall δ f τ u v U D := by
  unfold directCode codeCall
  exact Q.labelPlan_law _ (Q.codeScan_once _ _ _ _ _) (Q.codeScan_spec _ _ _ _)

end PathPrinting.Forest.Search
