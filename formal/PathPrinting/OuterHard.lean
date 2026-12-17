module

public import PathPrinting.OuterFilms

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Outer.Engine
open SimpleGraph Kruskal Electrical Locality Paid Portal

variable {V E : Type} {M : E → Type} {c : Engine V E M} {Q : Pricing} {A B : ℕ}

structure Runs (c : Engine V E M) (Q : Pricing) (A B : ℕ) : Prop where
  cut : ∀ x y, Builds Q (c.cut x y) ∧ Bound (c.cut x y) A
  middle : ∀ e x y a b, Builds Q (c.middle e x y a b) ∧ Bound (c.middle e x y a b) B

def hard (A B : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => A+(hard A B k+(B+hard A B k))

private theorem ret_runs {X : Type} (x : X) (n : ℕ) :
    Builds Q (ret x) ∧ Bound (ret x) n :=
  ⟨Builds.ret Q x,ret_bound x n⟩

private theorem seq_runs {X Y : Type} {p : Paid X} {f : X → Paid Y}
    (hp : Builds Q p ∧ Bound p A) (hf : ∀ x, Builds Q (f x) ∧ Bound (f x) B) :
    Builds Q (p.seq f) ∧ Bound (p.seq f) (A+B) :=
  ⟨hp.1.seq fun x => (hf x).1,hp.2.seq fun x => (hf x).2⟩

theorem follow_runs {p q : Film V} (hp : Builds Q p ∧ Bound p A)
    (hq : Builds Q q ∧ Bound q B) :
    Builds Q (follow p q) ∧ Bound (follow p q) (A+B) := by
  unfold follow
  refine seq_runs hp ?_
  rintro ⟨b,xs⟩
  cases b with
  | false =>
    simpa [Scribe.chain] using (ret_runs (Q := Q) (false,xs) B)
  | true =>
    simp only [Scribe.chain,ite_true]
    exact ⟨hq.1.send _,hq.2.send _⟩

theorem Runs.film [DecidableEq V] (h : Runs c Q A B) (k : ℕ) (x y : V) :
    Builds Q (c.film k x y) ∧ Bound (c.film k x y) (hard A B k) := by
  induction k generalizing x y with
  | zero =>
    rw [Engine.film,hard]
    exact ret_runs _ _
  | succ k ih =>
    rw [Engine.film,hard]
    by_cases hxy : x = y
    · rw [ite_eq_left hxy]
      exact ret_runs _ _
    · rw [ite_eq_right hxy]
      refine seq_runs (h.cut x y) ?_
      rintro (_|⟨e,a,b⟩)
      · exact ret_runs _ _
      · exact follow_runs (ih x a) (follow_runs (h.middle e x y a b) (ih b y))

end PathPrinting.Blocks.Outer.Engine
