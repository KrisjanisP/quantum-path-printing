module

public import PathPrinting.GroverPMF

@[expose] public section
noncomputable section
namespace PathPrinting.Grover
open Paid Confidence

variable {n : ℕ}

def attempt (hn : 0 < n) (mark : Fin n → Bool) :=
  next (checked hn mark 0) (randomLength hn mark)

theorem attempt_sound (hn : 0 < n) (mark : Fin n → Bool) :
    Sound (attempt hn mark) (fun i => mark i = true) :=
  (checked_sound hn mark 0).next (randomLength_sound hn mark)

theorem attempt_none (hn : 0 < n) {mark : Fin n → Bool}
    (h : ∃ i, mark i = true) : (attempt hn mark none).toReal ≤ 3/4 := by
  have hu (p : PMF (Option (Fin n))) : (p none).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono (by simp : (1 : ENNReal) ≠ ⊤)
      (p.coe_le_one none)
  rw [attempt,next_none]
  by_cases hs : density mark ≤ 1/2
  · exact (mul_le_of_le_one_left ENNReal.toReal_nonneg (hu _)).trans (sparse hn h hs)
  · apply (mul_le_of_le_one_right ENNReal.toReal_nonneg (hu _)).trans
    rw [checked_none]
    simp only [orbit,one_pow,mul_one]
    linarith

/-- Two lookups for each compute/uncompute, a direct test, a final
test and a lookup to recover the value at a returned address. -/
theorem ticket_fits (n : ℕ) (j : Fin (window n)) :
    2*j.val + 3 ≤ 2*window n + 2 := by omega

def search (mark : Fin n → Bool) (r : ℕ) : Paid (Option (Fin n)) :=
  if hn : 0 < n then reserve (retry (attempt hn mark) r) (r*(2*window n+2))
  else ret none

theorem search_sound (mark : Fin n → Bool) (r : ℕ) {i : Fin n} {u : ℕ}
    (hi : (some i,u) ∈ (search mark r).support) : mark i = true := by
  have hn := Nat.zero_lt_of_lt i.isLt
  rw [search,dite_eq_left hn] at hi
  obtain ⟨k,hk,he⟩ := (PMF.mem_support_map_iff _ _ _).mp hi
  have he' : k = some i := congrArg Prod.fst he
  subst k
  exact (attempt_sound hn mark).retry r i hk

theorem search_bound (mark : Fin n → Bool) (r : ℕ) :
    Bound (search mark r) (r*(2*window n+2)) := by
  rw [search]
  split
  · exact reserve_bound _ _
  · exact ret_bound _ _

/-- A fixed number of fresh attempts with a fixed predicate. Only
reporting absence in the presence of a mark can be an error. -/
theorem search_spec (mark : Fin n → Bool) (r : ℕ) :
    Meets (search mark r) (Answer (fun i => mark i = true))
      (10*r*Real.sqrt n) ((3/4:ℝ)^r) := by
  rw [search]
  split
  · rename_i hn
    have hs := (attempt_sound hn mark).retry r
    refine (hs.reserve_meets (δ := (3/4:ℝ)^r) (by positivity) ?_ _).weaken
      (fun _ h => h) ?_ le_rfl
    · intro h
      rw [retry_none]
      exact pow_le_pow_left₀ ENNReal.toReal_nonneg (attempt_none hn h) _
    · rw [Nat.cast_mul]
      nlinarith [mul_le_mul_of_nonneg_left (ticket_bound hn) (Nat.cast_nonneg (α := ℝ) r)]
  · rename_i hn
    exact ret_meets (fun ⟨i,_⟩ => hn (Nat.zero_lt_of_lt i.isLt)) (by positivity) (by positivity)

end PathPrinting.Grover
