module

public import PathPrinting.BitTrace

@[expose] public section
noncomputable section
namespace PathPrinting.Flat
open Scribe
variable {P : Pricing} {V S C : Type} [AddMonoid C]

/-- One execution with an arbitrary additive observation. No law or
continuation is allowed to inspect the accumulated value. -/
def tally (r : Flat P V S) (f : S → C) :
    ℕ → S → Paid (((Option Bool × List V) × ℕ) × C)
  | 0, _ => Paid.ret (((none, []), 0), 0)
  | k+1, x =>
    match r x with
    | .halt b w => PMF.pure ((((b, []), 1), f x), w)
    | .go v w y => (tally r f k y).map
        (fun z => (((keep v z.1.1.1, z.1.1.2+1), f x+z.1.2), w+z.2))
    | .ask p w _ next => ((ticket p w).seq (fun i => tally r f k (next i))).send
        (fun z => ((z.1.1, z.1.2+1), f x+z.2))

theorem tally_project (r : Flat P V S) (f : S → C)
    (g : C → ℕ) (h0 : g 0 = 0)
    (hadd : ∀ a b, g (a+b) = g a + g b) (k : ℕ) (x : S) :
    (tally r f k x).send (fun y => (y.1,g y.2)) = assess r (g ∘ f) k x := by
  induction k generalizing x with
  | zero => simp [tally, assess, Paid.send, Paid.ret, PMF.pure_map, h0]
  | succ k ih =>
    cases he : r x with
    | halt b w => simp [tally, assess, he, Paid.send, PMF.pure_map]
    | go v w y =>
      simp only [tally, assess, he, Paid.send, PMF.map_comp]
      have h := ih y
      simp only [Paid.send] at h
      rw [← h, PMF.map_comp]
      congr 1
      funext z
      simp [hadd]
    | ask p w ok next =>
      simp only [tally, assess, he, Paid.send, Paid.seq, ticket,
        PMF.bind_map, PMF.map_comp, PMF.map_bind]
      congr 1
      funext i
      simp only [Function.comp_apply]
      rw [PMF.map_comp]
      have h := ih (next i)
      simp only [Paid.send] at h
      rw [← h, PMF.map_comp]
      rw [PMF.map_comp]
      congr 1
      funext z
      simp [Function.comp_def, hadd]

/-- Any relation closed under componentwise addition propagates from
instructions to every supported prefix, including a zero-fuel stop. -/
theorem tally_closed {r : Flat P V S} {f : S → C} {R : ℕ → C → Prop}
    (h0 : R 0 0) (hadd : ∀ u v a b, R u a → R v b → R (u+v) (a+b))
    (hf : ∀ x, R (debit (r x)) (f x)) (k : ℕ) (x : S) :
    ∀ z ∈ (tally r f k x).support, R z.2 z.1.2 := by
  induction k generalizing x with
  | zero => simpa [tally, Paid.ret] using h0
  | succ k ih =>
    intro z hz
    have hx := hf x
    cases he : r x with
    | halt b w =>
      simp only [tally, he, PMF.mem_support_pure_iff] at hz
      subst z
      simpa only [he,debit] using hx
    | go _ w y =>
      simp only [tally, he] at hz
      obtain ⟨q, hq, hz⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
      subst z
      simp only [he,debit] at hx
      exact hadd _ _ _ _ hx (ih y q hq)
    | ask p w ok next =>
      simp only [tally, he, Paid.send, Paid.seq, ticket, PMF.bind_map,
        PMF.map_bind] at hz
      obtain ⟨i, hi, hz⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
      obtain ⟨q, hq, hz⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
      subst z
      simp only [Function.comp_apply] at hq
      obtain ⟨q', hq', hq⟩ := (PMF.mem_support_map_iff _ _ _).mp hq
      subst q
      simp only [he,debit] at hx
      exact hadd _ _ _ _ hx (ih (next i) q' hq')

end PathPrinting.Flat
