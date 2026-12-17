module

public import PathPrinting.Machine
public import PathPrinting.Decision

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.CutPlan

open SimpleGraph Hash Direction
variable {V : Type} {G : SimpleGraph V} {Q : CutPlan G} {r L : ℕ}

/-- Local component answers. The queried level gives the diameter
allowance. Estimates and tag replies are additionally keyed by the
entering level: two descents can ask for the same ancestor at the same
pin, and their calibrated estimates are allowed to differ. -/
structure Answers (V : Type) (r L : ℕ) where
  first : ℕ → SimpleGraph V → (Sym2 V → Bool) → Next V
  estimate : ℕ → ℕ → SimpleGraph V → V → ℕ
  table : ℕ → ℕ → SimpleGraph V → V → V → V → Fin (r+1) → Fin L → Replies
  lookup : ℕ → SimpleGraph V → V → Code r L → Option ℕ

/-- Top-first scan of the frames. A missing code inherits the previous
checkpoint, with the root at level zero implicit. For a saved direction
retain the level of its *preceding* checkpoint as the decoding domain. -/
def latest : Stack r L → ℕ
  | [] => 0
  | ⟨_,none⟩ :: s => latest s
  | ⟨_,some _⟩ :: s => s.length

def saved : Stack r L → Option (ℕ × Code r L)
  | [] => none
  | ⟨_,none⟩ :: s => saved s
  | ⟨_,some a⟩ :: s => some (latest s,a)

theorem latest_le (s : Stack r L) : latest s ≤ s.length := by
  induction s with
  | nil => exact le_rfl
  | cons a s ih =>
    rcases a with ⟨_,_ | _⟩ <;> simp only [latest,List.length_cons] <;> omega

def filterAt (Q : CutPlan G) (σ : Q.Seeds) (A : Q.Stamps) (i : ℕ) :=
  G.deleteEdges {e | Q.reject σ A e i = true}

theorem filterAt_eq (σ : Q.Seeds) (x : V) {i k : ℕ} (hi : i ≤ k) :
    Q.filterAt σ (Q.stamps σ x k) i = Q.graph σ x i :=
  (Q.restore σ hi (show (Q.graph σ x i).Reachable x x from Reachable.rfl)).2

namespace Answers
variable [Fintype V] (R : Answers V r L) (σ : Q.Seeds) (f : V ↪ Bits r)

def recover (s : Stack r L) (A : Q.Stamps) (x : V) : Option (V × V) :=
  let P := outside (Q.filterAt σ A s.length)
  match saved s with
  | none => R.first 0 (Q.filterAt σ A 0) P x Q.target
  | some (j,a) =>
    let K := Q.filterAt σ A j
    (unrank f (R.lookup j K x a)).bind (R.first j K P x)

def attempt (s : Stack r L) (A : Q.Stamps) (x : V) (e : V × V) :
    Option (Code r L) := by
  classical
  let K := Q.filterAt σ A (latest s)
  let J := Q.filterAt σ A s.length
  let U := R.estimate s.length (latest s) K x
  let D := R.estimate s.length s.length J x
  let j := widthExp r (64*U)
  exact if K.Adj e.1 e.2 then encode j U D (R.table s.length (latest s) K x e.1 e.2 j)
    else none

def calls : Q.Calls r L where
  exit := R.recover σ f
  tag := R.attempt σ
  one i A j := R.first i (Q.filterAt σ A i) (Q.singleHit σ (i+1) j)
  many i A D := R.first i (Q.filterAt σ A i) (Q.combinedHit σ (i+1) D)

variable (c : V → ℕ) (τ : Fin L → Seed r)

/-- The pointwise postconditions of component searches. They are required
only at route pins, in their own canonical graphs. The table describes
coupled label replies, not a simultaneous probability bound. -/
structure Correct : Prop where
  scan : ∀ i ≤ Q.m, ∀ x ∈ Q.route.support, ∀ P, ∀ {y} (q : (Q.graph σ x i).Walk x y),
    q.IsPath → R.first i (Q.graph σ x i) P x y = Forest.scan P q
  mass : ∀ k, ∀ i ≤ Q.m, ∀ x ∈ Q.route.support,
    let K := Q.graph σ x i
    (∑ z ∈ zone K x, c z) ≤ R.estimate k i K x ∧
      R.estimate k i K x ≤ 1024*(∑ z ∈ zone K x, c z)
  replies : ∀ k, ∀ i ≤ Q.m, ∀ x ∈ Q.route.support, ∀ u v,
    let K := Q.graph σ x i
    K.Reachable x u → K.Adj u v → ∀ j b, GraphReplies f c K x u v (τ b) j
      (R.table k i K x u v j b)
  read : ∀ i ≤ Q.m, ∀ x ∈ Q.route.support, ∀ a : Code r L, a.index < 2^r →
    TagLookup f (Q.graph σ x i) c τ a x (R.lookup i (Q.graph σ x i) x a)

end Answers
end PathPrinting.Forest.CutPlan
