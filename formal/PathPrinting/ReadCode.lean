module

public import PathPrinting.Encoding
public import PathPrinting.ReadBudget

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Search

open Direction Schedule
variable {V : Type} [Fintype V] {K : SimpleGraph V} (Q : Search K) {r L : ℕ}

def Limited {A : Type} (n m : ℕ) (g : Q.Reports (TagId r L) r → A) : Prop :=
  Q.Reads (TagId r L) r n g (fun e => m * Q.most n e)

namespace Limited
variable {Q} {A B : Type} {n m k : ℕ} {g : Q.Reports (TagId r L) r → A}

omit [Fintype V] in
lemma const (x : A) : Q.Limited (L := L) (r := r) n m (fun _ => x) :=
  Reads.weaken (.pure x) (fun _ => Nat.zero_le _)

omit [Fintype V] in
lemma bind (h : Q.Limited n m g) (f : A → Q.Reports (TagId r L) r → B)
    (hf : ∀ a, Q.Limited n k (f a)) :
    Q.Limited n (m+k) (fun e => f (g e) e) := by
  have hr := Reads.bind (Q := Q) f (fun _ e => k * Q.most n e) h hf
  exact hr.weaken (fun e => by rw [add_mul])

omit [Fintype V] in
lemma map (h : Q.Limited n m g) (f : A → B) :
    Q.Limited n m (fun e => f (g e)) := Reads.map Q h f

lemma ask (a : TagId r L) :
    Q.Limited n 1 (fun e : Q.Reports (TagId r L) r => Q.result e a) := by
  unfold Limited
  simp only [one_mul]
  exact Q.read_most n a

end Limited

lemma read_bucket (r n : ℕ) (i : Fin L) (k : ℕ) :
    Q.Limited n 1 (fun e : Q.Reports (TagId r L) r => (Q.replies e i).read k) := by
  by_cases hk : k < 2^r
  · simp only [replies,dite_eq_left hk]
    exact Limited.ask _
  simp only [replies,dite_eq_right hk]
  exact Limited.const _

lemma read_other (r n : ℕ) (i : Fin L) (k b : ℕ) :
    Q.Limited n 1 (fun e : Q.Reports (TagId r L) r => (Q.replies e i).exceptAt k b) := by
  by_cases hk : k < 2^r
  · by_cases hb : b < 2^r
    · simp only [replies,dite_eq_left hk,dite_eq_left hb]
      exact Limited.ask _
    simp only [replies,dite_eq_left hk,dite_eq_right hb]
    exact Limited.const _
  simp only [replies,dite_eq_right hk]
  exact Limited.const _

lemma read_position (j : Fin (r+1)) (U D n : ℕ) (i : Fin L) :
    Q.Limited (r := r) n 3 (fun e => tryCode j U D (Q.replies e i) i) := by
  have h : Q.Limited n 1 (fun e : Q.Reports (TagId r L) r => (Q.replies e i).first) :=
    Limited.ask (i,.inl ())
  apply h.bind (k := 2) (fun o e => o.bind fun k =>
    if k*D^2 ≤ 16*1024^2*U^2 then
      ((Q.replies e i).read k).bind fun b =>
        if (Q.replies e i).exceptAt k b = none then some (⟨i,j,k⟩ : Code r L) else none
    else none)
  rintro (_|k)
  · exact Limited.const _
  by_cases ha : k*D^2 ≤ 16*1024^2*U^2
  · simp only [Option.bind_some,ite_eq_left ha]
    apply (Q.read_bucket r n i k).bind (k := 1) (fun o e => o.bind fun b =>
      if (Q.replies e i).exceptAt k b = none then some (⟨i,j,k⟩ : Code r L) else none)
    rintro (_|b)
    · exact Limited.const _
    exact (Q.read_other r n i k b).map (fun o =>
      if o = none then some (⟨i,j,k⟩ : Code r L) else none)
  simp only [Option.bind_some,ite_eq_right ha]
  exact Limited.const _

lemma read_list (j : Fin (r+1)) (U D n : ℕ) (l : List (Fin L)) :
    Q.Limited (r := r) n (3*l.length)
      (fun e => l.findSome? (fun i => tryCode j U D (Q.replies e i) i)) := by
  induction l with
  | nil => exact Limited.const none
  | cons i l ih =>
    rw [List.length_cons,Nat.mul_succ,add_comm]
    have h := (Q.read_position j U D n i).bind (k := 3*l.length)
      (fun o e => match o with
        | some a => some a
        | none => l.findSome? (fun i => tryCode j U D (Q.replies e i) i))
      (by rintro (_|a); exact ih; exact Limited.const _)
    convert h using 1
    funext e
    rw [List.findSome?_cons]
    cases tryCode j U D (Q.replies e i) i <;> rfl

/-- This certificate uses at most three label-search allowances per
position. `most` bounds cost; its maximum is not evaluated by the tree. -/
theorem read_encode (j : Fin (r+1)) (U D n L : ℕ) :
    Q.Reads (TagId r L) r n (fun e => encode j U D (Q.replies e))
      (fun e => 3*L*Q.most n e) := by
  simpa only [Limited,List.length_finRange,encode] using Q.read_list j U D n (List.finRange L)

end PathPrinting.Forest.Search
