module

public import PathPrinting.Fees
public import PathPrinting.Archive

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.CutPlan.Entries.Archive

open SimpleGraph Hash Direction
variable {V I : Type} [Fintype V] {G : SimpleGraph V} {Q : CutPlan G}
  {σ : Q.Seeds} {r L : ℕ} {E : Q.Entries σ I} {c : V → ℕ}
  {p : I → Option I} {f : V ↪ Bits r} {τ : Fin L → Seed r}
  {s : I → Stack r L}

theorem readLevel_eq (D : E.Archive c p f τ) (hl : E.Lineage s D.tag D.par)
    {i v : I} (hp : p i = some v) : readLevel (s i) = latest (s v) := by
  classical
  induction hn : (s i).length using Nat.strong_induction_on generalizing i v with
  | ind n ih =>
    cases hpar : D.par i with
    | none =>
      have := D.parentless hpar
      rw [hp] at this
      contradiction
    | some u =>
      obtain ⟨_,rem,hs⟩ := hl.step i u hpar
      have hlen : (s u).length < n := by rw [← hn, hs]; simp
      have hlink := D.links.inheritPtr i
      rw [hpar] at hlink
      cases ht : D.tag u with
      | some a =>
        have huv : u = v := by
          simpa [ht] using hlink.symm.trans hp
        subst v
        simp [hs, ht, readLevel, saved]
      | none =>
        cases hpu : p u with
        | none =>
          have huv : u = v := by
            simpa [ht, hpu] using hlink.symm.trans hp
          subst v
          have hz := (D.first u hpu).1
          have hs0 : s u = [] := by
            have hd := hl.depth u
            have : (s u).length = 0 := by omega
            simpa using this
          simp [hs, ht, hs0, readLevel, saved, latest]
        | some w =>
          have hwv : w = v := by
            simpa [ht, hpu] using hlink.symm.trans hp
          subst v
          have hrec := ih (s u).length hlen hpu rfl
          simpa [hs, ht, readLevel, saved] using hrec

end PathPrinting.Forest.CutPlan.Entries.Archive
