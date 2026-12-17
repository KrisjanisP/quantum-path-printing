module

public import PathPrinting.FlatJoint

@[expose] public section
noncomputable section
namespace PathPrinting.Flat
open Scribe
variable {P : Pricing} {V S : Type}

def debit : FlatOp P V S → ℕ
  | .halt _ w => w
  | .go _ w _ => w
  | .ask _ w _ _ => w

def assess (r : Flat P V S) (f : S → ℕ) :
    ℕ → S → Paid (((Option Bool × List V) × ℕ) × ℕ)
  | 0, _ => Paid.ret (((none, []), 0), 0)
  | k+1, x =>
    match r x with
    | .halt b w => PMF.pure ((((b, []), 1), f x), w)
    | .go v w y => (assess r f k y).map
        (fun z => (((keep v z.1.1.1, z.1.1.2+1), f x+z.1.2), w+z.2))
    | .ask p w _ next => ((ticket p w).seq (fun i => assess r f k (next i))).send
        (fun z => ((z.1.1, z.1.2+1), f x+z.2))

theorem assess_send (r : Flat P V S) (f : S → ℕ) (k : ℕ) (x : S) :
    (assess r f k x).send Prod.fst = observe r k x := by
  induction k generalizing x with
  | zero => simp [assess, observe, Paid.send, Paid.ret, PMF.pure_map]
  | succ k ih =>
    cases he : r x with
    | halt b w => simp [assess, observe, he, Paid.send, PMF.pure_map]
    | go v w y =>
      simp only [assess, observe, he, Paid.send, PMF.map_comp]
      have h := ih y
      simp only [Paid.send] at h
      rw [← h, PMF.map_comp]
      rfl
    | ask p w ok next =>
      simp only [assess, observe, he, Paid.send, Paid.seq, ticket,
        PMF.bind_map, PMF.map_comp, PMF.map_bind]
      congr 1
      funext i
      simp only [Function.comp_apply]
      rw [PMF.map_comp]
      have h := ih (next i)
      simp only [Paid.send] at h
      rw [← h, PMF.map_comp]
      rw [PMF.map_comp]
      rfl

theorem assess_affine {r : Flat P V S} {f : S → ℕ} {u v : ℕ}
    (h : ∀ x, f x ≤ u * debit (r x) + v) (k : ℕ) (x : S) :
    ∀ z ∈ (assess r f k x).support, z.1.2 ≤ u*z.2 + v*z.1.1.2 := by
  have join {p q w m i : ℕ} (h₁ : p ≤ u*w+v) (h₂ : q ≤ u*m+v*i) :
      p+q ≤ u*(w+m)+v*(i+1) := by
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_one]
    omega
  induction k generalizing x with
  | zero => simp [assess, Paid.ret]
  | succ k ih =>
    intro z hz
    cases he : r x with
    | halt b w =>
      simp only [assess, he, PMF.mem_support_pure_iff] at hz
      subst z
      simpa [he, debit] using h x
    | go _ w y =>
      simp only [assess, he] at hz
      obtain ⟨q, hq, hz⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
      subst z
      have hx : f x ≤ u*w+v := by simpa [he, debit] using h x
      exact join hx (ih y q hq)
    | ask p w ok next =>
      simp only [assess, he, Paid.send, Paid.seq, ticket, PMF.bind_map,
        PMF.map_bind] at hz
      obtain ⟨i, hi, hz⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
      obtain ⟨q, hq, hz⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
      subst z
      simp only [Function.comp_apply] at hq
      obtain ⟨q', hq', hq⟩ := (PMF.mem_support_map_iff _ _ _).mp hq
      subst q
      have hx : f x ≤ u*w+v := by simpa [he, debit] using h x
      exact join hx (ih (next i) q' hq')

theorem assess_bound {r : Flat P V S} {f : S → ℕ} {u : ℕ}
    (h : ∀ x, f x ≤ u * debit (r x)) (k : ℕ) (x : S) :
    ∀ z ∈ (assess r f k x).support, z.1.2 ≤ u*z.2 := by
  simpa only [zero_mul,add_zero] using assess_affine (r := r) (v := 0) h k x

end PathPrinting.Flat
