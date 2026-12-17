module

public import PathPrinting.LocalCredit

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open Confidence

variable {S : Type}

structure Shrinks (go : S → Bool) (step : S → PMF (Option S)) (r : S → ℝ)
    (good : S → Prop) (reject : Prop) (L A E : ℝ) : Prop where
  pos : 0 < L
  scale : 0 ≤ A
  overhead : 0 ≤ E
  active : ∀ s, good s → go s = true → L ≤ r s
  bound : ∀ s, good s → go s = true →
    miss (step s) (progress r good reject s) ≤ A*(1/r s)+E

namespace Shrinks

variable {go : S → Bool} {step : S → PMF (Option S)} {r : S → ℝ}
  {good : S → Prop} {reject : Prop} {L A E : ℝ}

theorem uniform (h : Shrinks go step r good reject L A E) :
    LocalShrinks go step r good reject L L A 0 E := by
  refine ⟨h.pos,h.pos,h.scale,le_rfl,h.overhead,h.active,?_⟩
  intro s hs ht
  simpa using h.bound s hs ht

/-- The reciprocal term is paid out of decreasing credit. Only the
per-step error E pays a factor of the number of rounds. -/
theorem amortized (h : Shrinks go step r good reject L A E)
    (m : ℕ) (s : S) (hs : good s) (hr : r s < 16^m*L) :
    miss (retryJump go step m s) (stopped go good reject) ≤
      A*credit L (r s) + m*E := by
  simpa using h.uniform.amortized m s hs hr

theorem logarithmic (h : Shrinks go step r good reject L A E)
    (N : ℕ) (s : S) (hs : good s) (hr : r s ≤ N) (hl : 1 ≤ L) :
    let m := Nat.clog 2 (N+1)
    miss (retryJump go step m s) (stopped go good reject) ≤
      A*(16/(15*L)) + m*E := by
  simpa using h.uniform.logarithmic N s hs hr hl

end Shrinks
end PathPrinting.Electrical
