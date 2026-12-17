module

public import PathPrinting.StopFrame

@[expose] public section
noncomputable section
namespace PathPrinting

theorem Scribe.veto_limited {V S : Type} (bad : S → Bool) (q : Scribe V S)
    (k : ℕ) {x : S} (m : ℕ) (hx : bad x) :
    (veto bad q).limited k x m = Paid.ret (some false,[]) := by
  cases k with
  | zero => rfl
  | succ k =>
    simp [limited,veto,hx,Paid.timeout,Paid.ret]

namespace Forest.Dispatch

open Flat
variable {V : Type} [Fintype V] {a : ℕ}
  {G : SimpleGraph V} {s t : V} {hr : G.Reachable s t} {c : V → ℕ}
  {r : Dispatch V a}

/-- Between two boundaries the same suffix law applies for any veto.
The guard can affect only entry, after the previous commit. -/
theorem Realizes.stop_value (h : r.Realizes hr c)
    (bad : StreamState V a → Bool) (F B : ℕ) :
    Value (r.stopAt bad F B) r.invariant
      (r.future (Scribe.veto bad (streamStep hr a c)).limited) := by
  rintro ⟨x,k,b,_ | i⟩ hi
  · rw [future,stopAt]
    split
    · rename_i hx
      rw [Scribe.veto_limited _ _ _ _ hx]
      rfl
    · rename_i hx
      rw [code]
      split
      · rename_i hk
        rw [hk,Scribe.limited]
        rfl
      · rename_i hk
        rw [act_enter,h.step x _ hi]
        have he : k.val = (debit k 1).val+1 := by simp only [debit]; omega
        conv => lhs; rw [he,Scribe.limited]
        simp only [Scribe.veto,hx]
        rfl
  · exact r.act_inside _ x k b i hi

end Forest.Dispatch
end PathPrinting
