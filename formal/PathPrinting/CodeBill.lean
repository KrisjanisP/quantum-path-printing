module

public import PathPrinting.ReadCode

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Search

open Direction Schedule
variable {V : Type} [Fintype V] {K : SimpleGraph V} (Q : Search K) {r L : ℕ}

theorem readBill_spec {I : Type} [Fintype I] (r n : ℕ) (a : I) :
    Q.Reads I r n (fun e => (Q.result e a,Q.readPrice n e a))
      (fun e => Q.readPrice n e a) ∧
    ∀ e : Q.Reports I r, Q.readPrice n e a ≤ 1*Q.most n e := by
  constructor
  · convert Reads.map Q (Q.read_response r n a) (fun o =>
        (o.bind Prod.snd, match o with
          | none => prefixCost n (Q.K+1)
          | some (i,_) => memberWork r n i)) using 1
    funext e
    unfold result readPrice
    cases Q.response e a <;> rfl
  · intro e
    simpa only [one_mul, most] using
      (Finset.le_sup (f := Q.readPrice n e) (Finset.mem_univ a))

def BillOK {A : Type} (n m : ℕ)
    (p : Q.Reports (TagId r L) r → A × ℕ) : Prop :=
  Q.Reads (TagId r L) r n p (fun e => (p e).2) ∧
    ∀ e, (p e).2 ≤ m * Q.most n e

def billBind {A B : Type} (p : Q.Reports (TagId r L) r → A × ℕ)
    (f : A → Q.Reports (TagId r L) r → B × ℕ)
    (e : Q.Reports (TagId r L) r) : B × ℕ :=
  ((f (p e).1 e).1, (p e).2 + (f (p e).1 e).2)

namespace BillOK

omit [Fintype V]

lemma pure {A : Type} (n m : ℕ) (a : A) :
    Q.BillOK (r := r) (L := L) n m (fun _ => (a, 0)) := by
  constructor
  · exact Reads.pure _
  · intro e
    exact Nat.zero_le _

lemma bind {A B : Type} {n m k : ℕ}
    {p : Q.Reports (TagId r L) r → A × ℕ}
    (hp : Q.BillOK n m p) (f : A → Q.Reports (TagId r L) r → B × ℕ)
    (hf : ∀ a, Q.BillOK n k (f a)) :
    Q.BillOK n (m+k) (Q.billBind p f) := by
  constructor
  · exact Reads.bind (Q := Q)
      (fun ap e => ((f ap.1 e).1, ap.2 + (f ap.1 e).2))
      (fun ap e => (f ap.1 e).2) hp.1
      (fun ap => Reads.map Q (hf ap.1).1 (fun bp => (bp.1, ap.2 + bp.2)))
  · intro e
    simpa only [billBind, add_mul] using Nat.add_le_add (hp.2 e) ((hf (p e).1).2 e)

lemma map {A B : Type} {n m : ℕ}
    {p : Q.Reports (TagId r L) r → A × ℕ}
    (hp : Q.BillOK n m p) (f : A → B) :
    Q.BillOK n m (fun e => (f (p e).1, (p e).2)) := by
  exact ⟨Reads.map Q hp.1 (fun ap => (f ap.1, ap.2)), hp.2⟩

end BillOK

def billedAsk (n : ℕ) (a : TagId r L) (e : Q.Reports (TagId r L) r) :=
  (Q.result e a, Q.readPrice n e a)

def billedBucket (n : ℕ) (i : Fin L) (k : ℕ) (e : Q.Reports (TagId r L) r) :=
  if h : k < 2^r then Q.billedAsk n (i, .inr (.inl ⟨k,h⟩)) e else (none, 0)

def billedOther (n : ℕ) (i : Fin L) (k b : ℕ) (e : Q.Reports (TagId r L) r) :=
  if h : k < 2^r then
    if hb : b < 2^r then Q.billedAsk n (i, .inr (.inr (⟨k,h⟩,⟨b,hb⟩))) e
    else (none, 0)
  else (none, 0)

lemma billedAsk_ok (n : ℕ) (a : TagId r L) :
    Q.BillOK n 1 (Q.billedAsk n a) := Q.readBill_spec r n a

lemma billedBucket_ok (n : ℕ) (i : Fin L) (k : ℕ) :
    Q.BillOK n 1 (Q.billedBucket (r := r) n i k) := by
  by_cases h : k < 2^r
  · convert Q.billedAsk_ok n (i, .inr (.inl ⟨k,h⟩)) using 1
    funext e
    simp [billedBucket, h]
  · convert BillOK.pure Q (r := r) (L := L) n 1 (none : Option ℕ) using 1
    funext e
    simp [billedBucket, h]

lemma billedOther_ok (n : ℕ) (i : Fin L) (k b : ℕ) :
    Q.BillOK n 1 (Q.billedOther (r := r) n i k b) := by
  by_cases h : k < 2^r
  · by_cases hb : b < 2^r
    · convert Q.billedAsk_ok n (i, .inr (.inr (⟨k,h⟩,⟨b,hb⟩))) using 1
      funext e
      simp [billedOther, h, hb]
    · convert BillOK.pure Q (r := r) (L := L) n 1 (none : Option ℕ) using 1
      funext e
      simp [billedOther, h, hb]
  · convert BillOK.pure Q (r := r) (L := L) n 1 (none : Option ℕ) using 1
    funext e
    simp [billedOther, h]

def billedPosition (j : Fin (r+1)) (U D n : ℕ) (i : Fin L) :
    Q.Reports (TagId r L) r → Option (Code r L) × ℕ :=
  Q.billBind (Q.billedAsk n (i,.inl ())) fun o =>
    match o with
    | none => fun _ => (none,0)
    | some k =>
      if k*D^2 ≤ 16*1024^2*U^2 then
        Q.billBind (Q.billedBucket n i k) fun ob =>
          match ob with
          | none => fun _ => (none,0)
          | some b => fun e =>
            (if (Q.billedOther n i k b e).1 = none then some ⟨i,j,k⟩ else none,
              (Q.billedOther n i k b e).2)
      else fun _ => (none,0)

lemma billedPosition_ok (j : Fin (r+1)) (U D n : ℕ) (i : Fin L) :
    Q.BillOK n 3 (Q.billedPosition j U D n i) := by
  apply (Q.billedAsk_ok n (i,.inl ())).bind (k := 2)
  rintro (_|k)
  · exact BillOK.pure Q n 2 none
  by_cases h : k*D^2 ≤ 16*1024^2*U^2
  · simp only [ite_eq_left h]
    apply (Q.billedBucket_ok (r := r) n i k).bind (k := 1)
    rintro (_|b)
    · exact BillOK.pure Q n 1 none
    exact BillOK.map Q (Q.billedOther_ok (r := r) n i k b) (fun o =>
      if o = none then some (⟨i,j,k⟩ : Code r L) else none)
  · simp only [ite_eq_right h]
    exact BillOK.pure Q n 2 none

omit [Fintype V] in
lemma billedPosition_result (j : Fin (r+1)) (U D n : ℕ) (i : Fin L)
    (e : Q.Reports (TagId r L) r) :
    (Q.billedPosition j U D n i e).1 = tryCode j U D (Q.replies e i) i := by
  simp only [billedPosition, billBind, billedAsk, tryCode, replies]
  cases Q.result e (i,.inl ()) with
  | none => simp
  | some k =>
    simp only [Option.bind_some]
    by_cases hk : k*D^2 ≤ 16*1024^2*U^2
    · simp only [hk, ↓reduceIte, billBind]
      by_cases hr : k < 2^r
      · simp only [billedBucket, dite_eq_left hr, billedAsk]
        cases Q.result e (i,.inr (.inl ⟨k,hr⟩)) with
        | none => simp
        | some b =>
          simp only [Option.bind_some]
          by_cases hbr : b < 2^r <;> simp [billedOther, billedAsk, hr, hbr]
      · simp [billedBucket, hr]
    · simp only [hk, ↓reduceIte]

def billedList (j : Fin (r+1)) (U D n : ℕ) :
    List (Fin L) → Q.Reports (TagId r L) r → Option (Code r L) × ℕ
  | [], _ => (none,0)
  | i :: l, e => Q.billBind (Q.billedPosition j U D n i)
      (fun o => match o with
        | some a => fun _ => (some a,0)
        | none => billedList j U D n l) e

lemma billedList_ok (j : Fin (r+1)) (U D n : ℕ) (l : List (Fin L)) :
    Q.BillOK n (3*l.length) (Q.billedList j U D n l) := by
  induction l with
  | nil => exact BillOK.pure Q n 0 none
  | cons i l ih =>
    rw [List.length_cons, Nat.mul_succ, add_comm]
    have h := BillOK.bind Q (Q.billedPosition_ok j U D n i) (k := 3*l.length)
      (fun o => match o with
        | some a => fun _ => (some a,0)
        | none => Q.billedList j U D n l)
      (by rintro (_|a); exact ih; exact BillOK.pure Q n _ (some a))
    convert h using 1
    funext e
    rfl

omit [Fintype V] in
lemma billedList_result (j : Fin (r+1)) (U D n : ℕ) (l : List (Fin L))
    (e : Q.Reports (TagId r L) r) :
    (Q.billedList j U D n l e).1 =
      l.findSome? (fun i => tryCode j U D (Q.replies e i) i) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [billedList, billBind, List.findSome?_cons]
    rw [← Q.billedPosition_result j U D n i e]
    cases (Q.billedPosition j U D n i e).1 <;> simp_all

def codeBill (j : Fin (r+1)) (U D n : ℕ) (e : Q.Reports (TagId r L) r) : ℕ :=
  (Q.billedList j U D n (List.finRange L) e).2

theorem codeBill_spec (j : Fin (r+1)) (U D n L : ℕ) :
    Q.Reads (TagId r L) r n
      (fun e => (encode j U D (Q.replies e),Q.codeBill j U D n e))
      (Q.codeBill j U D n) ∧
    ∀ e : Q.Reports (TagId r L) r, Q.codeBill j U D n e ≤ 3*L*Q.most n e := by
  have h := Q.billedList_ok j U D n (List.finRange L)
  constructor
  · convert h.1 using 1
    funext e
    exact Prod.ext (by simpa [encode] using (Q.billedList_result j U D n (List.finRange L) e).symm) rfl
    rfl
  · simpa only [codeBill, List.length_finRange] using h.2

end PathPrinting.Forest.Search
