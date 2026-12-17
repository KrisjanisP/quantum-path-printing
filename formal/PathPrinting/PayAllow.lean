module

public import PathPrinting.PayShift
public import PathPrinting.RequestDeadline
public import PathPrinting.VerifierCharge
public import PathPrinting.VerifierFold

@[expose] public section
noncomputable section
namespace PathPrinting
open Paid
variable {A B V S : Type} {k : ℕ} {Q : Pricing} {step : Scribe V S} {ok : S → Prop}

theorem Paid.stretch_timeout (hk : 0 < k) (p : Paid A) (m : ℕ) :
    (stretch k p).timeout (k*m) = stretch k (p.timeout m) := by
  unfold stretch timeout
  rw [PMF.map_comp,PMF.map_comp]
  congr 1
  funext z
  simp only [Function.comp_def,mul_le_mul_iff_right₀ hk]
  split <;> rfl

theorem Paid.bind_support (p : PMF A) {f g : A → PMF B}
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  rw [← PMF.bindOnSupport_eq_bind,← PMF.bindOnSupport_eq_bind p g]
  congr 1
  funext a ha
  exact h a ha

namespace Scribe

/-- Only states reached from a valid initial continuation need have
an implementation. Closure covers all supported replies, including errors. -/
structure Payable (Q : Pricing) (k : ℕ) (step : Scribe V S) (ok : S → Prop) : Prop where
  builds : ∀ x, ok x → Builds Q (stretch k (step x))
  closed : ∀ x, ok x → ∀ v y t, (.inr (v,y),t) ∈ (step x).support → ok y

namespace Payable
variable (h : Payable Q k step ok)
include h

theorem next {x y : S} {v : Option V} {t m : ℕ} (hx : ok x)
    (hz : (some (.inr (v,y)),t) ∈ ((step x).timeout m).support) : ok y := by
  obtain ⟨⟨z,i⟩,hs,he⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
  split at he
  · have he' : z = .inr (v,y) := Option.some.inj (congrArg Prod.fst he)
    subst z
    exact h.closed x hx _ _ _ hs
  · simp at he

theorem surcharge (w : ℕ) : Payable Q k (step.surcharge w) ok := by
  let cost : Tick V S → ℕ
    | .inr (some _,_) => w
    | _ => 0
  constructor
  · intro x hx
    have hh := (h.builds x hx).reprice (fun z => z.2+k*cost z.1)
      (fun z _ => Nat.le_add_right _ _)
    simp only [stretch,Scribe.surcharge,PMF.map_comp,Function.comp_def,Nat.mul_add] at hh ⊢
    exact hh
  · intro x hx v y t hz
    obtain ⟨⟨z,i⟩,hs,he⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    have he' : z = .inr (v,y) := congrArg Prod.fst he
    subst z
    exact h.closed x hx _ _ _ hs

theorem compile :
    ∃ r : Timed Q V S, (∀ x m, (r x m).Within m) ∧
      ∀ x, ok x → ∀ m, (r x m).law = (stretch k (step x)).timeout m := by
  classical
  let guarded : Scribe V S := fun x => if ok x then stretch k (step x) else ret (.inl false)
  have hg (x : S) : Builds Q (guarded x) := by
    unfold guarded
    split
    · exact h.builds x ‹_›
    · exact Builds.ret _ _
  obtain ⟨r,hw,hl,_⟩ := Scribe.compile hg
  exact ⟨r,hw,fun x hx m => by simpa only [guarded,hx,↓reduceIte] using hl x m⟩

end Payable
end Scribe
end PathPrinting
