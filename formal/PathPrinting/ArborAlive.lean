module

public import PathPrinting.ArborFoldCheck

@[expose] public section
namespace PathPrinting.Physical.Halo.Test

variable {X G Z I : Type} [DecidableEq Z] (f : Test X G Z) (t : I → X)

def lift (z : Z) (b : Bool) (x : I → ℝ) : I → Z → Bool → ℝ :=
  fun i w c => if w = z ∧ c = b then x i else 0

def toggle (x : I → Z → Bool → ℝ) : I → Z → Bool → ℝ :=
  fun i z b => let v := f.capture (t i) z b; x i v.1 v.2

def usingBit (U : Bool → (I → ℝ) → I → ℝ) (x : I → Z → Bool → ℝ) :
    I → Z → Bool → ℝ :=
  fun i z b => U b (fun j => x j z b) i

/-- At an output index, the gate only uses inputs on its predicate level set. -/
def Respects (p : I → Bool) (U : Bool → (I → ℝ) → I → ℝ) :=
  ∀ b i (x y : I → ℝ), (∀ j, p j = p i → x j = y j) → U b x i = U b y i

theorem sandwich {U : Bool → (I → ℝ) → I → ℝ}
    (h : Respects (fun i => f.bit (t i)) U) (hz : ∀ b i, U b (fun _ => 0) i = 0)
    (x : I → ℝ) :
    f.toggle t (usingBit U (f.toggle t (lift f.seed false x))) =
      lift f.seed false (fun i => U (f.bit (t i)) x i) := by
  funext i z b
  by_cases hs : z = f.seed
  · subst z
    simp only [toggle, usingBit, clean]
    have hl : U (b ^^ f.bit (t i))
        (fun j => lift f.seed false x j f.seed ((b ^^ f.bit (t i)) ^^ f.bit (t j))) i =
        U (b ^^ f.bit (t i)) (fun j => lift f.seed false x j f.seed b) i := by
      refine h _ i _ _ ?_
      intro j hj
      change f.bit (t j) = f.bit (t i) at hj
      simp [hj]
    rw [hl]
    by_cases hb : b = false
    · subst b
      simp [lift]
    · simp [lift, hb, hz]
  · simp only [toggle, usingBit, capture_eq, lift, hs, false_and, ite_false]
    exact hz _ _

omit [DecidableEq Z] in
theorem toggle_twice (x : I → Z → Bool → ℝ) :
    f.toggle t (f.toggle t x) = x := by
  funext i z b
  simp only [toggle, restore]

end PathPrinting.Physical.Halo.Test
