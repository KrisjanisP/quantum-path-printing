module

public import PathPrinting.ReadTree

@[expose] public section
noncomputable section

namespace PathPrinting.Forest.Search

open Schedule

variable {V I : Type} [Fintype V] {G : SimpleGraph V} (Q : Search G)

def readPrice {r : ℕ} (n : ℕ) (e : Q.Reports I r) (a : I) :=
  match Q.response e a with
  | none => prefixCost n (Q.K+1)
  | some (i,_) => memberWork r n i

omit [Fintype V] in
lemma Reads.const {r n : ℕ} {A : Type} (x : A) (cost : ℕ) :
    Q.Reads I r n (fun _ => x) (fun _ => cost) :=
  Reads.weaken (Reads.pure x) (fun _ => Nat.zero_le _)

omit [Fintype V] in
lemma Reads.map {r n : ℕ} {A B : Type} {f : Q.Reports I r → A}
    {cost : Q.Reports I r → ℕ} (h : Q.Reads I r n f cost) (g : A → B) :
    Q.Reads I r n (fun e => g (f e)) cost := by
  have hh := Reads.bind (Q := Q) (fun x _ => g x) (fun _ _ => 0) h
    (fun x => Reads.pure (g x))
  simpa using hh

omit [Fintype V] in
private lemma read_test (r n : ℕ) (a : I) (i : Q.Clock) (j : ℕ) :
    Q.Reads I r n (fun e => tests (fun t => e (a,t)) i j)
      (fun _ => n*steps (4*tick i) 11) := by
  by_cases hj : j ≤ 2^r
  · let t : Fin (2^r+1) := ⟨j,Nat.lt_succ_of_le hj⟩
    have h := Reads.map Q (Reads.test (Q := Q) (r := r) (n := n) a (.inr (i,t)))
      (fun x => decide (1/8 < x))
    simpa [tests, hj, slotPrice, t] using h
  · simpa [tests, hj] using
      (Reads.const (Q := Q) (I := I) (r := r) (n := n) false (n*steps (4*tick i) 11))

omit [Fintype V] in
private lemma read_descend (r n : ℕ) (a : I) (i : Q.Clock) (depth lo : ℕ) :
    Q.Reads I r n (fun e => descend (tests (fun t => e (a,t)) i) depth lo)
      (fun _ => depth*(n*steps (4*tick i) 11)) := by
  induction depth generalizing lo with
  | zero => simpa [descend] using
      (Reads.const (Q := Q) (I := I) (r := r) (n := n) lo 0)
  | succ depth ih =>
    have h := Reads.bind (Q := Q)
      (fun v e => if v then descend (tests (fun t => e (a,t)) i) depth lo
        else descend (tests (fun t => e (a,t)) i) depth (lo+2^depth))
      (fun _ _ => depth*(n*steps (4*tick i) 11))
      (Q.read_test r n a i (lo+2^depth)) (by
        intro v
        cases v
        · exact ih _
        · exact ih _)
    simpa [descend, Nat.succ_mul, Nat.add_comm] using h

omit [Fintype V] in
private lemma read_member (r n : ℕ) (a : I) (i : Q.Clock) :
    Q.Reads I r n (fun e => memberLabel (tests (fun t => e (a,t)) i) r)
      (fun _ => (r+1)*(n*steps (4*tick i) 11)) := by
  have h := Reads.bind (Q := Q)
    (fun v e => if v then some (descend (tests (fun t => e (a,t)) i) r 0) else none)
    (fun _ _ => r*(n*steps (4*tick i) 11))
    (Q.read_test r n a i (2^r)) (by
      intro v
      cases v
      · exact Reads.const Q none _
      · exact Reads.map Q (Q.read_descend r n a i r 0) some)
  simpa [memberLabel, Nat.add_mul, Nat.add_comm] using h

theorem read_response (r n : ℕ) (a : I) :
    Q.Reads I r n (fun e => Q.response e a) (fun e => Q.readPrice n e a) := by
  have h := Reads.bind (Q := Q)
    (fun o e => o.map fun i => (i, memberLabel (tests (fun t => e (a,t)) i) r))
    (fun o _ => o.elim 0 (fun i => (r+1)*(n*steps (4*tick i) 11)))
    (Q.read_stop r n a) (by
      rintro (_|i)
      · exact Reads.pure none
      · exact Reads.map Q (Q.read_member r n a i) (fun v => some (i,v)))
  apply Reads.weaken h
  intro e
  unfold readPrice response memberAnswer
  cases hfirst : first (fun t => e (a,.inl t)) (1/128) with
  | none => simp [endIndex]
  | some i =>
    simp only [Option.map_some, Option.elim_some, endIndex]
    unfold memberWork prefixCost
    ring_nf
    exact le_rfl

theorem read_result (r n : ℕ) (a : I) :
    Q.Reads I r n (fun e => Q.result e a) (fun e => Q.readPrice n e a) := by
  exact Reads.map Q (Q.read_response r n a) (fun o => o.bind Prod.snd)

end PathPrinting.Forest.Search
