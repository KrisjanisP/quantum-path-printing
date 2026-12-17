module

public import PathPrinting.BadWalk

@[expose] public section

noncomputable section

namespace PathPrinting.SeedWalk

open BadWalk

variable {S : Type}

noncomputable def monitor (B : Finset S)
    (U : EuclideanSpace ℝ S →ₗ[ℝ] EuclideanSpace ℝ S) : List Bool → EuclideanSpace ℝ S
  | [] => WithLp.toLp 2 (fun _ => 1)
  | b::bs => if b then BadWalk.mask B (U (monitor B U bs)) else U (monitor B U bs)

theorem compress (B : Finset S) (U : EuclideanSpace ℝ S →ₗ[ℝ] EuclideanSpace ℝ S)
    (hone : U (WithLp.toLp 2 (fun _ => 1)) = WithLp.toLp 2 (fun _ => 1))
    (bs : List Bool) (hb : 0 < bs.count true) :
    ∃ (a : ℕ) (ds : List ℕ), ds.length + 1 = bs.count true ∧
      (∀ d ∈ ds, 1 ≤ d) ∧ monitor B U bs = (U^a) (BadWalk.survival B U ds) := by
  have hzero (bs : List Bool) (hz : bs.count true = 0) :
      monitor B U bs = WithLp.toLp 2 (fun _ => 1) := by
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      cases b with
      | false => simpa [monitor, hone] using congrArg U (ih (by simpa using hz))
      | true => simp at hz
  have hmask : BadWalk.mask B (WithLp.toLp 2 (fun _ => 1)) = BadWalk.indicator B := by
    classical
    ext x
    simp [BadWalk.mask_apply, BadWalk.indicator]
  induction bs with
  | nil => simp at hb
  | cons b bs ih =>
    cases b with
    | false =>
      have hb' : 0 < bs.count true := by simpa using hb
      obtain ⟨a, ds, hlen, hds, heq⟩ := ih hb'
      refine ⟨a+1, ds, ?_, hds, ?_⟩
      · simpa using hlen
      · simp only [monitor, Bool.false_eq_true, ite_false, heq, pow_succ', mul_apply_eq_comp]
    | true =>
      by_cases hz : bs.count true = 0
      · refine ⟨0, [], ?_, ?_, ?_⟩
        · simp [hz]
        · simp
        · simp [monitor, hzero bs hz, hone, hmask, BadWalk.survival]
      · have hb' : 0 < bs.count true := Nat.pos_of_ne_zero hz
        obtain ⟨a, ds, hlen, hds, heq⟩ := ih hb'
        refine ⟨0, (a+1)::ds, ?_, ?_, ?_⟩
        · simp only [List.length_cons, List.count_cons_self]
          omega
        · intro d hd
          rcases List.mem_cons.mp hd with rfl | hd
          · omega
          · exact hds d hd
        · simp only [monitor, ite_true, heq, BadWalk.survival,
            pow_zero, pow_succ', mul_apply_eq_comp]
          rfl

end PathPrinting.SeedWalk
