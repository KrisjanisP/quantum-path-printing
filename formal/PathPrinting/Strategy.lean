module

public import PathPrinting.Fresh

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Search

open Schedule
open scoped PathPrinting.GraphFlow
variable {V : Type} [Fintype V] {G : SimpleGraph V} (Q : Search G)

def rate (i : Q.Clock) := max (steps (4*tick i) 11) (steps (longClock i) 17)

def testSteps : Q.Test → ℕ
  | .inl t => steps (ComponentTest.atClock t) 11
  | .inr (i,.inl _) => steps (4*tick i) 11
  | .inr (i,.inr _) => steps (longClock i) 17

abbrev Computation (k : ℕ) (A : Type) := Q.Observations k → Q.Samples → A

/-- A decision tree certificate. A branch may depend only on previously
returned answers. Only controlled walk powers are charged. The second
function bounds the cost pointwise, including on erroneous inputs. -/
inductive Strategy (n k : ℕ) :
    {A : Type} → Q.Computation k A → Q.Computation k ℕ → Prop where
  | pure {A : Type} (a : A) : Strategy n k (fun _ _ => a) (fun _ _ => 0)
  | test (q : Q.FreshTest k) :
    Strategy n k (fun e _ => e q) (fun _ _ => n * Q.testSteps q.2)
  | draw (r : Q.FreshRow) (t : ℕ) (ht : t < k) :
    Strategy n k (fun _ ω => ω r t) (fun _ _ => steps (longClock r.2.1) 17)
  | bind {A B : Type} {f : Q.Computation k A} {c : Q.Computation k ℕ}
      (g : A → Q.Computation k B) (d : A → Q.Computation k ℕ)
      (h : Strategy n k f c) (hg : ∀ a, Strategy n k (g a) (d a)) :
    Strategy n k (fun e ω => g (f e ω) e ω) (fun e ω => c e ω + d (f e ω) e ω)
  | weaken {A : Type} {f : Q.Computation k A} {c d : Q.Computation k ℕ}
      (h : Strategy n k f c) (hle : ∀ e ω, c e ω ≤ d e ω) : Strategy n k f d

def Within (n k : ℕ) {A : Type} (m : ℕ) (f : Q.Computation k A) : Prop :=
  Q.Strategy n k f (fun _ _ => m)

namespace Within
variable {Q} {n k m l : ℕ} {A B : Type} {f : Q.Computation k A}

lemma const (a : A) : Q.Within n k m (fun _ _ => a) :=
  Strategy.weaken (.pure a) (fun _ _ => Nat.zero_le _)

lemma mono (h : Q.Within n k m f) (hle : m ≤ l) : Q.Within n k l f :=
  Strategy.weaken h (fun _ _ => hle)

lemma bind (h : Q.Within n k m f) (g : A → Q.Computation k B)
    (hg : ∀ a, Q.Within n k l (g a)) :
    Q.Within n k (m+l) (fun e ω => g (f e ω) e ω) :=
  Strategy.bind g (fun _ _ _ => l) h hg

lemma map (h : Q.Within n k m f) (g : A → B) :
    Q.Within n k m (fun e ω => g (f e ω)) :=
  (h.bind (l := 0) (fun a _ _ => g a) (fun _ => const _)).mono (by omega)

end Within

lemma present_cost (n k : ℕ) (p : Phase V k) (i : Q.Clock)
    (z : Option G.edgeSet) (x y : V) :
    Q.Within n k (n*Q.rate i) (fun e _ => Q.present (Q.slice e p) i z x y) := by
  have h : Q.Within n k (n*steps (4*tick i) 11)
      (fun e _ => e (p,.inr (i,.inl (z,x,y)))) := Strategy.test _
  exact (h.mono (Nat.mul_le_mul_left n (le_max_left _ _))).map (fun r => decide (1/8 < r))

lemma ask_cost (n k : ℕ) (i : Q.Clock) (f : ℕ) (left : Bool) (x y : V) :
    Q.Within n k (n*Q.rate i) (fun e _ => Q.ask e i f left x y) := by
  classical
  by_cases h : x = y
  · simp only [ask, ite_eq_left h]
    exact Within.const _
  by_cases hf : f < rounds V
  · simp only [ask, ite_eq_right h, dite_eq_left hf]
    exact (Q.present_cost n k _ i none x y).map Bool.not
  · simp only [ask, ite_eq_right h, dite_eq_right hf]
    exact Within.const _

lemma signal_cost (n k : ℕ) (p : Phase V k) (i : Q.Clock)
    (j : Q.Scale) (extra : Bool) (x y : V) :
    Q.Within n k (n*Q.rate i) (fun e _ => Q.signal (Q.slice e p) i j extra x y) := by
  classical
  by_cases h : x = y
  · simp only [signal, ite_eq_left h]
    exact Within.const _
  simp only [signal, ite_eq_right h]
  have hs : Q.Within n k (n*steps (longClock i) 17)
      (fun e _ => e (p,.inr (i,.inr (j,extra,x,y)))) := Strategy.test _
  exact hs.mono (Nat.mul_le_mul_left n (le_max_right _ _))

lemma length_cost (n k : ℕ) (p : Phase V k) (i : Q.Clock)
    (j : Q.Scale) (x y : V) :
    Q.Within n k (n*Q.rate i) (fun e _ => Q.lengthAt (Q.slice e p) i j x y) :=
  (Q.signal_cost n k p i j true x y).map fun r =>
    4*(2:ℝ)^j.val * (1 / min 1 (max (1/2) r) - 1)

end PathPrinting.Forest.Search
