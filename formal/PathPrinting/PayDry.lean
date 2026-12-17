module

public import PathPrinting.PayAllow
public import PathPrinting.ContestRead

@[expose] public section
noncomputable section
namespace PathPrinting
open Paid

/-- Local deadline and private verifier. On a completed tick we pass
only the updated verifier, the next state and the remaining budget.
An interrupted request is never issued. -/
theorem Scribe.Payable.consume {V S B : Type} {step : Scribe V S} {k : ℕ}
    {Q : Pricing} {ok : S → Prop} (h : Payable Q k step ok) (hk : 0 < k)
    (update : B → V → B) (n : ℕ) (x : S) (hx : ok x) (m : ℕ) (q : B) :
    Builds Q (stretch k (step.consume update n x m q)) := by
  induction n generalizing x m q with
  | zero =>
    simp only [Scribe.consume,stretch,ret,PMF.pure_map]
    exact Builds.pure Q _ _
  | succ n ih =>
    let p := (step x).timeout m
    obtain ⟨r,_,hr⟩ := (h.builds x hx).interrupt (k*m)
    rw [stretch_timeout hk] at hr
    have hb : Builds Q (stretch k p) := ⟨r,hr⟩
    let cont : Option (Tick V S) × ℕ → Paid (Option B)
      | (none,_) => ret none
      | (some (.inl b),_) => ret (if b then some q else none)
      | (some (.inr (v,y)),t) =>
        stretch k (step.consume update n y (m-t/k) (v.toList.foldl update q))
    have hh : Builds Q ((stretch k p).reveal.seq cont) := by
      apply hb.receipt.seq_support
      intro z hz
      obtain ⟨a,ha,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
      obtain ⟨⟨_|(b|⟨v,y⟩),t⟩,ht,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ha
      · exact Builds.ret _ _
      · exact Builds.ret _ _
      · exact ih y (h.next hx ht) _ _
    have he : (stretch k p).reveal.seq cont =
        stretch k (step.consume update (n+1) x m q) := by
      simp only [reveal,stretch,seq,Scribe.consume,PMF.bind_map,PMF.map_bind]
      apply bind_support
      rintro ⟨_|(b|⟨v,y⟩),t⟩ ht
      · have ht' : t = m := by
          obtain ⟨_,_,he⟩ := (PMF.mem_support_map_iff _ _ _).mp ht
          split at he
          · simp at he
          · exact congrArg Prod.snd he.symm
        subst t
        simp [cont,ret,PMF.pure_map]
      · simp [cont,ret,PMF.pure_map]
      · simp only [cont,Nat.mul_div_cancel_left _ hk,stretch,PMF.map_comp,
          Function.comp_def,Nat.mul_add]
    rw [← he]
    exact hh

namespace Electrical
variable {V I S : Type} [DecidableEq V]
  {k : ℕ} {Q : Pricing} {step : Scribe (Arrow V I) S} {ok : S → Prop}

theorem dry_code (h : Scribe.Payable Q k step ok) (hk : 0 < k)
    (fuel : ℕ) (s : S) (hs : ok s) (m fee : ℕ)
    (read : Fetch V I) (x y : V) (e f : Sym2 V) (n : ℕ) :
    Subsidy Q k 0 (dry step fuel s m fee read x y e f n) := by
  unfold dry
  exact (Subsidy.zero.mpr
    ((h.surcharge fee).consume hk (Verifier.feed read e f n) fuel s hs m
      (Verifier.start x))).send _

end Electrical
end PathPrinting
