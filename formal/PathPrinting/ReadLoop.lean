module

public import PathPrinting.BandRun

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open Confidence

def inspect {S Z : Type} (read : S → PMF Z) (s : S) : PMF (S × Z) :=
  (read s).map (fun z => (s,z))

def rescan {S Z : Type} (read : S → PMF Z) (step : S × Z → PMF (Option S))
    (a : S × Z) : PMF (Option (S × Z)) :=
  (step a).bind fun
    | none => PMF.pure none
    | some t => (inspect read t).map some

def monitored {S Z : Type} (read : S → PMF Z) (go : S × Z → Bool)
    (step : S × Z → PMF (Option S)) (n : ℕ) (s : S) :=
  (inspect read s).bind (retryJump go (rescan read step) (Nat.clog 2 (n+1)))

theorem monitored_bound {S Z : Type} (read : S → PMF Z) (go : S × Z → Bool)
    (step : S × Z → PMF (Option S)) (r : S → ℝ) (good : S → Prop)
    (ok : S × Z → Prop) (reject : Prop) {L U A C E ρ : ℝ}
    (hl : 1 ≤ L) (hu : 0 < U) (ha : 0 ≤ A) (hc : 0 ≤ C)
    (he : 0 ≤ E) (hρ : 0 ≤ ρ)
    (hr : ∀ s, good s → miss (read s) (fun z => ok (s,z)) ≤ ρ)
    (active : ∀ a, ok a → go a = true → L ≤ r a.1)
    (bound : ∀ a, ok a → go a = true →
      miss (step a) (progress r good reject a.1) ≤
        A*(1/r a.1)+(if U ≤ r a.1 then C*(1/r a.1) else 0)+E)
    (n : ℕ) (s : S) (hs : good s) (hn : r s ≤ n) :
    miss (monitored read go step n s) (stopped go ok reject) ≤
      ρ+(A*(16/(15*L))+C*(16/(15*U))+Nat.clog 2 (n+1)*(E+ρ)) := by
  have hm (t : S) : miss (inspect read t) ok =
      miss (read t) (fun z => ok (t,z)) := by
    simp only [inspect, miss, PMF.toOuterMeasure_map_apply, Set.preimage_ofPred_eq]
  have H : LocalShrinks go (rescan read step) (fun a => r a.1) ok reject L U A C (E+ρ) := by
    refine ⟨by linarith, hu, ha, hc, add_nonneg he hρ, active, ?_⟩
    intro a hgood hgo
    have h := miss_bind (bound a hgood hgo) hρ
      (f := fun o => match o with
        | none => PMF.pure none
        | some t => (inspect read t).map some)
      (good := progress (fun a : S × Z => r a.1) ok reject a) ?_
    · simpa only [rescan, add_assoc] using h
    · intro o ho
      cases o with
      | none =>
        exact (miss_pure (show progress (fun a : S × Z => r a.1) ok reject a none from ho)).le.trans hρ
      | some t =>
        have ht : good t ∧ 16*r t ≤ r a.1 := ho
        have : miss ((inspect read t).map some)
            (progress (fun a : S × Z => r a.1) ok reject a) =
            miss (inspect read t) ok := by
          simp only [inspect, miss, PMF.toOuterMeasure_map_apply, Set.preimage_ofPred_eq, progress]
          congr 2
          ext z
          simp [ht.2]
        rw [this, hm]
        exact hr t ht.1
  have hnonneg : 0 ≤ A*(16/(15*L))+C*(16/(15*U))+
      Nat.clog 2 (n+1)*(E+ρ) := by positivity
  unfold monitored
  refine miss_bind (ok := fun a => a.1 = s ∧ ok a) (δ := ρ) (ε := A*(16/(15*L))+C*(16/(15*U))+
      Nat.clog 2 (n+1)*(E+ρ)) ?_ hnonneg ?_
  · simpa only [inspect, miss, PMF.toOuterMeasure_map_apply, Set.preimage_ofPred_eq,
      Prod.fst, true_and] using hr s hs
  · intro a ha'
    have h := H.logarithmic n a ha'.2 ?_ hl
    · exact h
    · simpa only [ha'.1] using hn

end PathPrinting.Electrical
