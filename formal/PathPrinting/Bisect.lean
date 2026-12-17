module

public import PathPrinting.BalanceTest
public import PathPrinting.Orient
public import PathPrinting.Intervals

@[expose] public section
namespace PathPrinting.Forest
open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {x y : V}

/-- Reference answer, reading a walk in order and retaining orientation. -/
def scan (P : Sym2 V → Bool) : {a b : V} → G.Walk a b → Option (V × V)
  | _, _, .nil => none
  | a, _, .cons (v := b) _ w => if P s(a,b) then some (a,b) else scan P w

lemma scan_none (P : Sym2 V → Bool) (p : G.Walk x y) :
    scan P p = none ↔ ∀ e ∈ p.edges, P e = false := by
  induction p with
  | nil => simp [scan]
  | @cons a b c h w ih =>
    cases he : P s(a,b) <;> simp [scan,he,ih]

lemma scan_append (P : Sym2 V → Bool) {z : V} (l : G.Walk x y) (r : G.Walk y z) :
    scan P (l.append r) = (scan P l).or (scan P r) := by
  induction l with
  | nil => simp [scan]
  | @cons a b c h w ih =>
    cases he : P s(a,b) <;> simp [scan,he,ih]

/-- Only the endpoint pair and fuel are passed on a recursive call.
The two tests of a round can use separate fresh streams. -/
def drive (P : Sym2 V → Bool) (hit : ℕ → Bool → V → V → Bool)
    (split : ℕ → V → V → Option (V × V)) : ℕ → V → V → Option (V × V)
  | 0, _, _ => none
  | k+1, a, b =>
    if hit k false a b then
      match split k a b with
      | none => none
      | some (u,v) =>
        if hit k true a u then drive P hit split k a u
        else if P s(u,v) then some (u,v)
        else drive P hit split k v b
    else none

def bisect (P : Sym2 V → Bool) (hit : V → V → Bool)
    (split : ℕ → V → V → Option (V × V)) :=
  drive P (fun _ _ => hit) split

def GoodSplit (p : G.Walk x y) (out : Option (V × V)) : Prop :=
  ∃ (u v : V) (l : G.Walk x u) (r : G.Walk v y) (h : G.Adj u v),
    out = some (u,v) ∧ p = l.append (Walk.cons h r) ∧
      10*l.length ≤ 9*p.length ∧ 10*r.length ≤ 9*p.length

lemma next_fuel {n m k : ℕ} (h : 9^(k+1)*n < 10^(k+1)) (hshrink : 10*m ≤ 9*n) :
    9^k*m < 10^k := by
  rw [pow_succ,pow_succ] at h
  nlinarith [Nat.mul_le_mul_left (9^k) hshrink]

lemma drive_scan (P : Sym2 V → Bool) (hit : ℕ → Bool → V → V → Bool)
    (split : ℕ → V → V → Option (V × V)) (p : G.Walk x y) (fuel : ℕ)
    (htest : ∀ k < fuel, ∀ t, ∀ ⦃a b⦄ (w : G.Walk a b), w.IsSubwalk p →
      (hit k t a b = false ↔ scan P w = none))
    (hsplit : ∀ k < fuel, ∀ ⦃a b⦄ (w : G.Walk a b), w.IsSubwalk p →
      hit k false a b = true → GoodSplit w (split k a b)) :
    ∀ k ≤ fuel, ∀ ⦃a b⦄ (w : G.Walk a b), w.IsSubwalk p →
      9^k*w.length < 10^k → drive P hit split k a b = scan P w := by
  intro k
  induction k with
  | zero =>
    intro _ a b w _ hlen
    have hzero : w.length = 0 := by simpa using hlen
    cases w <;> simp_all only [Walk.length_cons, Nat.succ_ne_zero, drive, scan]
  | succ k ih =>
    intro hk a b w hw hlen
    rw [drive]
    cases hhit : hit k false a b with
    | false => simp [(htest k hk false w hw).mp hhit]
    | true =>
      obtain ⟨u,v,l,r,h,hs,hjoin,hl,hr⟩ := hsplit k hk w hw hhit
      have hleft : l.IsSubwalk p :=
        Walk.IsSubwalk.trans (show l.IsSubwalk w from ⟨.nil,Walk.cons h r,by simpa using hjoin⟩) hw
      have hright : r.IsSubwalk p :=
        (r.isSubwalk_cons h).trans (Walk.IsSubwalk.trans
          (show (Walk.cons h r).IsSubwalk w from ⟨l,.nil,by simpa using hjoin⟩) hw)
      simp only [hs, ite_true,hjoin,scan_append,scan]
      cases ht : hit k true a u with
      | false =>
        simp only [Bool.false_eq_true,ite_false,(htest k hk true l hleft).mp ht,Option.none_or]
        cases he : P s(u,v)
        · exact ih (by omega) r hright (next_fuel hlen hr)
        · rfl
      | true =>
        have hne : scan P l ≠ none := fun hno => by
          have := (htest k hk true l hleft).mpr hno
          simp [ht] at this
        rw [ite_eq_left rfl, ih (by omega) l hleft (next_fuel hlen hl)]
        cases hsc : scan P l
        · exact (hne hsc).elim
        · rfl

lemma bisect_scan (P : Sym2 V → Bool) (hit : V → V → Bool)
    (split : ℕ → V → V → Option (V × V)) (p : G.Walk x y) (fuel : ℕ)
    (htest : ∀ ⦃a b⦄ (w : G.Walk a b), w.IsSubwalk p →
      (hit a b = false ↔ scan P w = none))
    (hsplit : ∀ k < fuel, ∀ ⦃a b⦄ (w : G.Walk a b), w.IsSubwalk p →
      hit a b = true → GoodSplit w (split k a b)) :
    ∀ k ≤ fuel, ∀ ⦃a b⦄ (w : G.Walk a b), w.IsSubwalk p →
      9^k*w.length < 10^k → bisect P hit split k a b = scan P w :=
  drive_scan P (fun _ _ => hit) split p fuel (fun _ _ _ => htest) hsplit

/-- Binary first-cut search with forest disconnection tests and accepted
splits. The hypotheses are only on contiguous pieces of the given path. -/
theorem first_cut (hG : G.IsAcyclic) (p : G.Walk x y) (hp : p.IsPath)
    (P : Sym2 V → Bool) (hit : V → V → Bool)
    (split : ℕ → V → V → Option (V × V)) (n : ℕ) (hn : p.length ≤ n)
    (htest : ∀ ⦃a b⦄ (w : G.Walk a b), w.IsSubwalk p →
      (hit a b = false ↔ (G.deleteEdges {e | P e = true}).Reachable a b))
    (hsplit : ∀ k < 7*(Nat.log 2 n+1), ∀ ⦃a b⦄ (w : G.Walk a b), w.IsSubwalk p →
      hit a b = true → GoodSplit w (split k a b)) :
    bisect P hit split (7*(Nat.log 2 n+1)) x y = scan P p := by
  apply bisect_scan P hit split p _ _ hsplit _ le_rfl p (p.isSubwalk_rfl)
  · exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hn) (bisection_fuel n)
  · intro a b w hw
    rw [htest w hw,scan_none,reachable_deleteEdges_iff_path_avoids hG w
      (Walk.isPath_of_isSubwalk hw hp)]
    simp

end PathPrinting.Forest
