module

public import PathPrinting.PaidPrepare

@[expose] public section
noncomputable section

namespace PathPrinting.Paid

def Positive {X : Type} (p : Paid X) := ∀ z ∈ p.support, 0 < z.2

theorem Positive.send {X Y : Type} {p : Paid X} (hp : Positive p)
    (g : X → Y) : Positive (p.send g) := by
  intro z hz
  obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
  exact hp a ha

theorem Positive.seq {X Y : Type} {p : Paid X} (hp : Positive p)
    (f : X → Paid Y) : Positive (p.seq f) := by
  intro z hz
  obtain ⟨a, ha, hb⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
  obtain ⟨b, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hb
  have h := hp a ha
  simp only
  omega

theorem positive_tail {X Y : Type} (p : Paid X) {f : X → Paid Y}
    (hf : ∀ a, Positive (f a)) : Positive (p.seq f) := by
  intro z hz
  obtain ⟨a, _, hb⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
  obtain ⟨b, hb', rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hb
  have h := hf a.1 b hb'
  simp only
  omega

end PathPrinting.Paid

namespace PathPrinting.Forest.CutPlan

open SimpleGraph

variable {V : Type} {G : SimpleGraph V}

theorem prep_positive (Q : CutPlan G) (x y : V) (i : ℕ) (A : Q.Stamps)
    (single : Fin Q.L → V → V → Paid (Option (V × V)))
    (joint : Finset (Fin Q.L) → V → V → Paid (Option (V × V)))
    (hL : 0 < Q.L) (hs : ∀ j a b, Paid.Positive (single j a b)) :
    Paid.Positive (Q.prepCall x y i A single joint) := by
  classical
  have hc : ∀ j, Paid.Positive (countCall (single j) y (Q.N^16+1) x) := by
    intro j
    rw [countCall]
    exact (hs j x y).seq _
  have ho : Paid.Positive (overloadedCall
      (fun j => countCall (single j) y (Q.N^16+1) x)
      (Q.N^16) (List.finRange Q.L)) := by
    cases h : List.finRange Q.L with
    | nil =>
        have hl := congrArg List.length h
        simp at hl
        omega
    | cons j l =>
        rw [overloadedCall]
        exact (hc j).seq _
  exact ho.seq _

end PathPrinting.Forest.CutPlan
