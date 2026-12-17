module

public import PathPrinting.PulseSteps

@[expose] public section
noncomputable section
namespace PathPrinting

namespace Operation
variable {P U : Pricing} {A : Type} {d : ℕ}

def relax (f : ∀ X p w, P X p w → U X p w) : Operation P A d → Operation U A d
  | .halt a => .halt a
  | .spend w next => .spend w next
  | .ask p w ok next => .ask p w (f _ _ _ ok) next

def Allowed (P : Pricing) : Operation U A d → Prop
  | .halt _ => True
  | .spend _ _ => True
  | .ask p w _ _ => P _ p w
end Operation

namespace Plan
variable {P U : Pricing} {A : Type} {d m : ℕ}

def relax (f : ∀ X p w, P X p w → U X p w) (M : Plan P A d) : Plan U A d :=
  ⟨M.init, fun s => (M.step s).relax f⟩

theorem relax_allowed (f : ∀ X p w, P X p w → U X p w)
    (M : Plan P A d) (s : Register d) : ((M.relax f).step s).Allowed P := by
  cases h : M.step s <;> simp [relax, Operation.relax, Operation.Allowed, *]

private theorem relax_semantics (f : ∀ X p w, P X p w → U X p w)
    (M : Plan P A d) (k : ℕ) :
    ∀ s m, ((M.relax f).Safe k s m ↔ M.Safe k s m) ∧
      ((M.relax f).Active k s ↔ M.Active k s) ∧
      (M.relax f).execute k s = M.execute k s := by
  induction k with
  | zero => intro s m; simp [Safe, Active, execute]
  | succ k ih =>
    intro s m
    have hstep : (M.relax f).step s = (M.step s).relax f := rfl
    have hs (s : Register d) (m : ℕ) := (ih s m).1
    have ha (s : Register d) := (ih s 0).2.1
    have he (s : Register d) := (ih s 0).2.2
    cases h : M.step s <;>
      simp only [Safe, Active, execute, hstep, h, Operation.relax, hs, ha, he, and_self]

theorem Fast.relax {M : Plan P A d} {p : Paid A} (h : M.Fast p m)
    (f : ∀ X p w, P X p w → U X p w) : (M.relax f).Fast p m := by
  intro k hk
  obtain ⟨hs, ha, he⟩ := h k hk
  obtain ⟨hs', ha', he'⟩ := relax_semantics f M k M.init m
  exact ⟨hs'.mpr hs, ha'.mpr ha, he'.trans he⟩

end Plan
end PathPrinting
