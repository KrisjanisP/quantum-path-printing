module

public import PathPrinting.SharedProjection
public import PathPrinting.BallObservation
public import PathPrinting.PayAllow

@[expose] public section
noncomputable section
namespace PathPrinting
open Paid

variable {P : Pricing} {V S A B : Type} {d : ℕ}

theorem Recipe.Within.before {r : Recipe P A} {k : A → Recipe P B} {m : ℕ}
    (h : (r.follow k).Within m) : r.Within m := by
  induction r generalizing m with
  | stop => trivial
  | reserve w t ih => exact ⟨h.1,ih h.2⟩
  | ask p w ok f ih => exact ⟨h.1,fun x => ih x (h.2 x)⟩

theorem Timetable.logged_within (r : Timetable P d A) {t e : ℕ} (ht : t ≤ e) :
    (r.logged t e).Within (e-t) := by
  apply Recipe.Within.before (k := fun z => .stop z.1)
  rw [r.logged_eq,r.run_eq t e ht]
  exact Recipe.trim_within _ _

namespace Scribe
variable (D : Observer P) (r : S → Timetable P d (Tick V S))

/-- Return the committed writes, timer events and both sensor counters.
The next tick gets only the new state and the *returned* absolute time.
The deadline `e` is fixed for the whole run. -/
def absolute (e : ℕ) : ℕ → S → ℕ → Paid ((Option Bool × List V) × ℕ × ℕ × ℕ)
  | 0, _, _ => ret ((some false,[]),0,0,0)
  | k+1, x, t => (D.watch ((r x).logged t e)).bind fun z =>
    let a := z.1.1.2.2
    let c := z.1.2
    match z.1.1.1 with
    | none => PMF.pure (((none,[]),a,c),z.2)
    | some (.inl b) => PMF.pure (((some b,[]),a,c),z.2)
    | some (.inr (v,y)) =>
      (absolute e k y z.1.1.2.1).map fun w =>
        ((keep v w.1.1,a+w.1.2.1,c.1+w.1.2.2.1,c.2+w.1.2.2.2),z.2+w.2)

def relative (x : S) (m : ℕ) := (r x).flat.trim m

theorem absolute_law (e k : ℕ) (x : S) (t : ℕ) (ht : t ≤ e) :
    (absolute D r e k x t).send Prod.fst = execute (relative r) k x (e-t) := by
  induction k generalizing t x with
  | zero => simp [absolute,execute,send,ret,PMF.pure_map]
  | succ k ih =>
    rw [absolute,execute,send,PMF.map_bind,relative,← Timetable.run_eq _ _ _ ht,
      ← Timetable.logged_law,← D.watch_law,send,send,PMF.bind_map,PMF.bind_map]
    apply Paid.bind_support
    rintro ⟨⟨⟨q,u,a⟩,c⟩,w⟩ hz
    have hr : ((q,u,a),w) ∈ ((r x).logged t e).law.support := by
      rw [← D.watch_law]
      exact (PMF.mem_support_map_iff _ _ _).mpr ⟨_,hz,rfl⟩
    obtain ⟨hu,he,_⟩ := (r x).logged_bound t e ht _ hr
    dsimp only at hu he
    subst u
    dsimp only [Function.comp_apply]
    rcases q with _ | (b|⟨v,y⟩)
    · have hq : (none,w) ∈ ((r x).flat.law.timeout (e-t)).support := by
        rw [← Recipe.trim_law,← Timetable.run_eq _ _ _ ht,← Timetable.logged_law]
        exact (PMF.mem_support_map_iff _ _ _).mpr ⟨_,hr,rfl⟩
      obtain ⟨z,_,hc⟩ := (PMF.mem_support_map_iff _ _ _).mp hq
      split at hc
      · simp at hc
      · have : e-t = w := congrArg Prod.snd hc
        simp only [PMF.pure_map,this]
    · simp only [PMF.pure_map]
    · dsimp only
      rw [show e-t-w = e-(t+w) by omega,← ih y _ he,send,PMF.map_comp,PMF.map_comp]
      rfl

/-- The one unpaid guard can occur only on final timeout. The bound
has no factor depending on depth, number of attempts, or outer fuel. -/
theorem absolute_bound (e k : ℕ) (x : S) (t : ℕ) (ht : t ≤ e) :
    ∀ z ∈ (absolute D r e k x t).support,
      z.1.2.1 ≤ 4*z.2+1 ∧ z.1.2.2.1+z.1.2.2.2 ≤ z.2 ∧ t+z.2 ≤ e := by
  induction k generalizing t x with
  | zero =>
    intro z hz
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hz
    simp [ht]
  | succ k ih =>
    intro z hz
    rw [absolute] at hz
    obtain ⟨⟨⟨⟨q,u,a⟩,c⟩,w⟩,hy,hz⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
    have hc := (D.watch_bound _ ((r x).logged_within ht) _ hy).1
    have hr : ((q,u,a),w) ∈ ((r x).logged t e).law.support := by
      rw [← D.watch_law]
      exact (PMF.mem_support_map_iff _ _ _).mpr ⟨_,hy,rfl⟩
    obtain ⟨hu,he,ha⟩ := (r x).logged_bound t e ht _ hr
    dsimp only at hu he ha hc
    subst u
    rcases q with _ | (b|⟨v,y⟩)
    · obtain rfl := (PMF.mem_support_pure_iff _ _).mp hz
      exact ⟨ha,hc,he⟩
    · obtain rfl := (PMF.mem_support_pure_iff _ _).mp hz
      simp only [Option.isSome_some,↓reduceIte] at ha
      exact ⟨by dsimp; omega,hc,he⟩
    · obtain ⟨b,hb,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
      obtain ⟨hi,hj,hk⟩ := ih y _ he b hb
      simp only [Option.isSome_some,↓reduceIte] at ha
      dsimp only
      omega

end Scribe
end PathPrinting
