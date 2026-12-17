module

public import PathPrinting.FlatControl

@[expose] public section
noncomputable section
namespace PathPrinting.Flat
open Scribe
variable {P : Pricing} {V S : Type}

/-- Run the machine while recording the number of executed instructions. -/
def observe (r : Flat P V S) : ℕ → S → Paid ((Option Bool × List V) × ℕ)
  | 0, _ => Paid.ret ((none,[]),0)
  | k+1, x =>
    match r x with
    | .halt b w => PMF.pure (((b,[]),1),w)
    | .go v w y => (observe r k y).map
        (fun z => ((keep v z.1.1,z.1.2+1),w+z.2))
    | .ask p w _ next => ((ticket p w).seq (fun i => observe r k (next i))).send
        (fun z => (z.1,z.2+1))

theorem observe_send (r : Flat P V S) (k : ℕ) (x : S) :
    (observe r k x).send Prod.fst = run r k x := by
  induction k generalizing x with
  | zero => simp [observe, run, Paid.send, Paid.ret, PMF.pure_map]
  | succ k ih =>
    cases he : r x with
    | halt b w => simp [observe, run, he, act, Paid.send, PMF.pure_map]
    | go v w y =>
      simp only [observe, run, he, act, Paid.send, PMF.map_comp]
      have h := ih y
      simp only [Paid.send] at h
      rw [← h, PMF.map_comp]
      rfl
    | ask p w ok next =>
      simp only [observe, run, he, act, Paid.send, Paid.seq, ticket,
        PMF.bind_map, PMF.map_comp, PMF.map_bind]
      congr 1
      funext i
      simp only [Function.comp_apply]
      rw [PMF.map_comp]
      have h := ih (next i)
      simp only [Paid.send] at h
      rw [← h, PMF.map_comp]
      rfl

theorem observe_path {r : Flat P V S} {k m : ℕ} {x : S}
    (h : Safe r k x m) (z : ((Option Bool × List V) × ℕ) × ℕ)
    (hz : z ∈ (observe r k x).support) : Path r x (z.1.1,z.2) z.1.2 := by
  induction k generalizing x m z with
  | zero => simp [Safe] at h
  | succ k ih =>
    cases he : r x with
    | halt b w =>
      simp only [observe, he, PMF.mem_support_pure_iff] at hz
      subst z
      exact .halt he
    | go v w y =>
      simp only [Safe, he] at h
      simp only [observe, he] at hz
      obtain ⟨q, hq, hz⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
      subst z
      exact .go he (ih h.2 q hq)
    | ask p w ok next =>
      simp only [Safe, he] at h
      simp only [observe, he, Paid.send, Paid.seq, ticket, PMF.bind_map,
        PMF.map_bind] at hz
      obtain ⟨i, hi, hz⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
      obtain ⟨q, hq, hz⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
      subst z
      simp only [Function.comp_apply] at hq
      obtain ⟨q', hq', hq⟩ := (PMF.mem_support_map_iff _ _ _).mp hq
      subst q
      exact .ask p ok next i he hi (ih (h.2 i hi) q' hq')

end PathPrinting.Flat
