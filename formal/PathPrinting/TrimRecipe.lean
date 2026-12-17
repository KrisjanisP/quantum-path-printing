module

public import PathPrinting.Recipe

@[expose] public section
noncomputable section
namespace PathPrinting

variable {A X : Type} {P : Pricing}

namespace Recipe

/-- Every request, including every continuation at a zero-probability
reply, fits the residual budget before it is issued. -/
def Within : Recipe P A → ℕ → Prop
  | .stop _, _ => True
  | .reserve w t, m => w ≤ m ∧ t.Within (m-w)
  | .ask _ w _ k, m => w ≤ m ∧ ∀ x, (k x).Within (m-w)

def trim : Recipe P A → ℕ → Recipe P (Option A)
  | .stop a, _ => .stop (some a)
  | .reserve w t, m =>
      if w ≤ m then .reserve w (t.trim (m-w)) else .reserve m (.stop none)
  | .ask p w ok k, m =>
      if w ≤ m then .ask p w ok (fun x => (k x).trim (m-w)) else .reserve m (.stop none)

theorem trim_within (t : Recipe P A) (m : ℕ) : (t.trim m).Within m := by
  induction t generalizing m with
  | stop => trivial
  | reserve w t ih =>
    by_cases hw : w ≤ m <;> simp [trim,hw,Within,ih]
  | ask p w ok k ih =>
    by_cases hw : w ≤ m <;> simp [trim,hw,Within,ih]

theorem ticket_timeout (p : PMF X) (w m : ℕ) (g : X → Paid A) :
    ((ticket p w).seq g).timeout m =
      if w ≤ m then (ticket p w).seq (fun x => (g x).timeout (m-w))
      else PMF.pure (none,m) := by
  rw [Paid.timeout_seq]
  unfold Paid.timeout ticket
  rw [PMF.map_comp,PMF.bind_map]
  by_cases hw : w ≤ m
  · simp only [Function.comp_def,hw,↓reduceIte,Paid.seq,PMF.bind_map]
  · simp only [Function.comp_def,hw,↓reduceIte]
    exact PMF.map_const _ _

theorem trim_law (t : Recipe P A) (m : ℕ) : (t.trim m).law = t.law.timeout m := by
  induction t generalizing m with
  | stop a =>
    simp [trim,law,Paid.timeout,Paid.ret,PMF.pure_map]
  | reserve w t ih =>
    have ht := ticket_timeout (PMF.pure ()) w m (fun _ => t.law)
    rw [ticket,PMF.pure_map] at ht
    rw [law,ht,trim]
    split
    · rw [law,ih]
    · exact bill _ _
  | ask p w ok k ih =>
    rw [law,ticket_timeout,trim]
    split
    · simp only [law,ih]
    · exact bill _ _

end Recipe

theorem Builds.interrupt {p : Paid A} (h : Builds P p) (m : ℕ) :
    ∃ t : Recipe P (Option A), t.Within m ∧ t.law = p.timeout m := by
  obtain ⟨t,rfl⟩ := h
  exact ⟨t.trim m,t.trim_within m,t.trim_law m⟩

end PathPrinting
