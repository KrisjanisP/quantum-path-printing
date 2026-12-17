module

public import PathPrinting.SharedTimer

@[expose] public section
namespace PathPrinting

namespace Recipe
variable {P : Pricing} {B : Type}

def Post (R : B → ℕ → Prop) : Recipe P B → ℕ → Prop
  | .stop b, t => R b t
  | .reserve w s, t => s.Post R (t+w)
  | .ask _ w _ f, t => ∀ x, (f x).Post R (t+w)

theorem Post.support {R : B → ℕ → Prop} (s : Recipe P B) (t : ℕ)
    (h : s.Post R t) : ∀ z ∈ s.law.support, R z.1 (t+z.2) := by
  induction s generalizing t with
  | stop b =>
    intro z hz
    simp only [law, Paid.ret, PMF.mem_support_pure_iff] at hz
    subst z
    simpa [Post] using h
  | reserve w s ih =>
    intro z hz
    simp only [law, Paid.seq] at hz
    obtain ⟨⟨x,v⟩,hx,hy⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
    simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hx
    rcases hx with ⟨_,rfl⟩
    obtain ⟨y,hy',he⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
    subst z
    simpa [Nat.add_assoc] using ih (t+v) h y hy'
  | ask p w ok f ih =>
    intro z hz
    simp only [law, Paid.seq] at hz
    obtain ⟨⟨x,v⟩,hx,hy⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
    obtain ⟨q,hq,he⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
    cases he
    obtain ⟨y,hy',he⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
    subst z
    simpa [Nat.add_assoc] using ih x (t+w) (h x) y hy'
end Recipe

namespace Timetable
variable {P : Pricing} {A B : Type} {d : ℕ}

theorem eval_post (r : Timetable P d A) (t e i : ℕ) (ht : t ≤ e)
    (k : Option A → ℕ → ℕ → Recipe P B) (R : B → ℕ → Prop)
    (hk : ∀ z u a, t ≤ u → u ≤ e → a ≤ i+4*(u-t)+(if z.isSome then 0 else 1) →
      (k z u a).Post R u) :
    (r.eval t e i k).Post R t := by
  induction r generalizing t e i with
  | done a =>
    exact hk _ _ _ le_rfl ht (by omega)
  | gap w r ih =>
    by_cases hw : t+w ≤ e
    · simp only [eval, hw, ↓reduceIte, Recipe.Post]
      apply ih _ _ _ hw k
      intro z u a hu he ha
      apply hk z u a (by omega) he
      have : min w 1 ≤ w := Nat.min_le_left _ _
      omega
    · simp only [eval, hw, ↓reduceIte, Recipe.Post]
      have he : t+(e-t) = e := by omega
      rw [he]
      exact hk none e (i+1) ht le_rfl (by simp)
  | ask p w ok f ih =>
    by_cases hw : t+w ≤ e
    · simp only [eval, hw, ↓reduceIte, Recipe.Post]
      intro x
      apply ih x _ _ _ hw k
      intro z u a hu he ha
      apply hk z u a (by omega) he
      have : min w 1 ≤ w := Nat.min_le_left _ _
      omega
    · simp only [eval, hw, ↓reduceIte, Recipe.Post]
      have he : t+(e-t) = e := by omega
      rw [he]
      exact hk none e (i+1) ht le_rfl (by simp)
  | call hj m child next ih ih' =>
    by_cases hw : t+1 ≤ e
    · simp only [eval, hw, ↓reduceIte, Recipe.Post]
      apply ih _ _ _ (by omega) _
      intro z u a hu he ha
      have ha' : a ≤ i+2+4*(u-(t+1))+1 := by split at ha <;> omega
      have hlim : t+1 + min m (e-(t+1)) ≤ e := by
        have := Nat.min_le_right m (e-(t+1))
        omega
      split
      · apply ih' z u e (a+1) (by omega) k
        intro z' u' a' hu' he' ha'
        apply hk z' u' a' (by omega) he'
        omega
      · apply hk none u (a+1) (by omega) (by omega)
        omega
    · simp only [eval, hw, ↓reduceIte, Recipe.Post]
      have he : t+(e-t) = e := by omega
      rw [he]
      exact hk none e (i+1) ht le_rfl (by simp)

def logged (r : Timetable P d A) (t e : ℕ) :=
  r.eval t e 0 fun z u a => Recipe.stop (z,u,a)

theorem logged_post (r : Timetable P d A) (t e : ℕ) (ht : t ≤ e) :
    (r.logged t e).Post (fun x v => x.2.1 = v ∧ v ≤ e ∧
      x.2.2 ≤ 4*(v-t)+(if x.1.isSome then 0 else 1)) t := by
  apply r.eval_post t e 0 ht
  intro z u a hu he ha
  exact ⟨rfl,he,by simpa only [zero_add] using ha⟩

theorem logged_bound (r : Timetable P d A) (t e : ℕ) (ht : t ≤ e)
    (z : (Option A × ℕ × ℕ) × ℕ) (hz : z ∈ (r.logged t e).law.support) :
    z.1.2.1 = t+z.2 ∧ t+z.2 ≤ e ∧ z.1.2.2 ≤ 4*z.2+(if z.1.1.isSome then 0 else 1) := by
  have h := Recipe.Post.support (r.logged t e) t (r.logged_post t e ht) z hz
  simpa using h
end Timetable
end PathPrinting
