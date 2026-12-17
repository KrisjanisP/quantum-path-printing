module

public import PathPrinting.Flat

@[expose] public section
noncomputable section
namespace PathPrinting.Flat
open Scribe
variable {P : Pricing} {V S : Type} {r : Flat P V S} {x : S} {k m : ℕ}

theorem support_iff_path (h : Safe r k x m) (z : Page V) :
    z ∈ (run r k x).support ↔ ∃ n, Path r x z n := by
  induction k generalizing x m z with
  | zero => simp [Safe] at h
  | succ k ih =>
    cases he : r x with
    | halt b w =>
      simp only [run, he, act, PMF.mem_support_pure_iff]
      constructor
      · intro hz
        subst z
        exact ⟨1, .halt he⟩
      · rintro ⟨n, t⟩
        cases t with
        | halt hs => cases he.symm.trans hs; rfl
        | go hs _ => cases he.symm.trans hs
        | ask _ _ _ _ hs _ _ => cases he.symm.trans hs
    | go v w y =>
      simp only [Safe, he] at h
      simp only [run, he, act]
      constructor
      · intro hz
        obtain ⟨q, hq, hz⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
        subst z
        obtain ⟨n, ht⟩ := (ih h.2 q).mp hq
        exact ⟨n+1, .go he ht⟩
      · rintro ⟨n, t⟩
        cases t with
        | halt hs => cases he.symm.trans hs
        | go hs ht =>
          cases he.symm.trans hs
          apply (PMF.mem_support_map_iff _ _ _).mpr
          exact ⟨_, (ih h.2 _).mpr ⟨_, ht⟩, rfl⟩
        | ask _ _ _ _ hs _ _ => cases he.symm.trans hs
    | ask p w ok next =>
      simp only [Safe, he] at h
      simp only [run, he, act, Paid.seq, ticket, PMF.bind_map]
      constructor
      · intro hz
        obtain ⟨i, hi, hz⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
        obtain ⟨q, hq, hz⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
        subst z
        obtain ⟨n, ht⟩ := (ih (h.2 i hi) q).mp hq
        exact ⟨n+1, .ask p ok next i he hi ht⟩
      · rintro ⟨n, t⟩
        cases t with
        | halt hs => cases he.symm.trans hs
        | go hs _ => cases he.symm.trans hs
        | ask p' ok' next' i hs hi ht =>
          cases he.symm.trans hs
          apply (PMF.mem_support_bind_iff _ _ _).mpr
          refine ⟨i, hi, ?_⟩
          apply (PMF.mem_support_map_iff _ _ _).mpr
          exact ⟨_, (ih (h.2 i hi) _).mpr ⟨_, ht⟩, rfl⟩

end PathPrinting.Flat
