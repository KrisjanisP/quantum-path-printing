module

public import PathPrinting.SharedWindow

@[expose] public section
namespace PathPrinting

/-- Local calls have a strictly smaller active-frame allowance. The caller
prepays one unit for entering and leaving a scope, outside its child's cap.
Only the optional result, never the counter or the clock, selects `next`. -/
inductive Timetable (P : Pricing) : ℕ → Type → Type 1 where
  | done {d A} (a : A) : Timetable P d A
  | gap {d A} (w : ℕ) (next : Timetable P d A) : Timetable P d A
  | ask {d A X} (p : PMF X) (w : ℕ) (h : P X p w) (next : X → Timetable P d A) :
      Timetable P d A
  | call {d j A X} (hj : j < d) (m : ℕ) (child : Timetable P j X)
      (next : Option X → Timetable P d A) : Timetable P d A

namespace Timetable
variable {P : Pricing} {A B : Type} {d : ℕ}

/-- Reference implementation with a separate trim inside every call. -/
def flat {d : ℕ} {A : Type} : Timetable P d A → Recipe P A
  | .done a => .stop a
  | .gap w t => .reserve w t.flat
  | .ask p w h f => .ask p w h fun a => (f a).flat
  | .call _ m child next =>
    .reserve 1 ((child.flat.trim m).follow fun x => (next x).flat)

/-- One absolute time `t` and the earliest active deadline `e`. The last
counter `i` observes positive-price guards (including failed tests), pushes
and pops. Zero-price reserves and asks need no clock operation. On entry
save only `e` and the bit saying whether the new scope owns a timeout.
The callback threads the updated tick count through the return. -/
def eval {d : ℕ} {A : Type} : Timetable P d A → ℕ → ℕ → ℕ →
    (Option A → ℕ → ℕ → Recipe P B) → Recipe P B
  | .done a, t, _, i, k => k (some a) t i
  | .gap w r, t, e, i, k =>
    if t+w ≤ e then .reserve w (r.eval (t+w) e (i+min w 1) k)
    else .reserve (e-t) (k none e (i+1))
  | .ask p w h f, t, e, i, k =>
    if t+w ≤ e then .ask p w h fun a => (f a).eval (t+w) e (i+min w 1) k
    else .reserve (e-t) (k none e (i+1))
  | .call _ m child next, t, e, i, k =>
    if t+1 ≤ e then
      let owns := decide (m ≤ e-(t+1))
      let limit := t+1 + min m (e-(t+1))
      .reserve 1 (child.eval (t+1) limit (i+2) fun z u a =>
        if z.isSome || owns then (next z).eval u e (a+1) k else k none u (a+1))
    else .reserve (e-t) (k none e (i+1))

theorem eval_eq (r : Timetable P d A) (t e i : ℕ) (ht : t ≤ e)
    (k : Option A → ℕ → ℕ → Recipe P B) (g : Option A → ℕ → Recipe P B)
    (hk : ∀ z u a, u ≤ e → k z u a = g z u) :
    r.eval t e i k = Recipe.atExit g (r.flat.trim (e-t)) t := by
  induction r generalizing t e i with
  | done a => exact hk _ _ _ ht
  | gap w _ ih | ask _ w _ _ ih =>
    by_cases hw : t+w ≤ e
    · simp only [eval,flat,Recipe.trim,hw,show w ≤ e-t by omega,↓reduceIte,Recipe.atExit,
        show e-t-w = e-(t+w) by omega]
      first
      | rw [ih _ _ _ hw k g hk]
      | exact congrArg (Recipe.ask _ _ _) (funext fun x => ih x _ _ _ hw k g hk)
    · simp only [eval,flat,Recipe.trim,hw,show ¬w ≤ e-t by omega,↓reduceIte,Recipe.atExit,
        Nat.add_sub_of_le ht,hk _ _ _ le_rfl]
  | call hj m child next ih ih' =>
    by_cases hw : t+1 ≤ e
    · simp only [eval,flat,Recipe.trim,hw,show 1 ≤ e-t by omega,↓reduceIte,Recipe.atExit,
        show e-t-1 = e-(t+1) by omega,Recipe.trim_window,Nat.add_sub_of_le hw]
      apply congrArg (Recipe.reserve 1)
      conv_rhs => rw [← show t+1 + min m (e-(t+1)) - (t+1) = min m (e-(t+1)) by omega]
      apply ih _ _ _ (by omega)
      intro z u a hu
      simp only [Recipe.resume,Bool.or_eq_true,decide_eq_true_eq]
      split
      · exact ih' z _ _ _ (by omega) k g hk
      · exact hk _ _ _ (by omega)
    · simp only [eval,flat,Recipe.trim,hw,show ¬1 ≤ e-t by omega,↓reduceIte,Recipe.atExit,
        Nat.add_sub_of_le ht,hk _ _ _ le_rfl]

def run (r : Timetable P d A) (t e : ℕ) :=
  r.eval t e 0 fun z _ _ => Recipe.stop z

/-- Structural equality includes all requests, reserves, failure
branches and continuations, including those of probability zero. -/
theorem run_eq (r : Timetable P d A) (t e : ℕ) (ht : t ≤ e) :
    r.run t e = r.flat.trim (e-t) :=
  (r.eval_eq t e 0 ht _ (fun z _ => .stop z) (by intros; rfl)).trans
    (Recipe.atExit_stop _ _)

end Timetable
end PathPrinting
