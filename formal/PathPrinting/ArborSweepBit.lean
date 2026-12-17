module

public import PathPrinting.ArborCaptures
public import PathPrinting.ArborStripe

@[expose] public section
noncomputable section
namespace PathPrinting.Physical.Halo
open Blocks.Triad Comparison

variable {I Z : Type} {p q : ℕ}

def load [DecidableEq Z] (e : Z) (x : I → ℝ) : I → Z → ℝ :=
  fun i z => if z = e then x i else 0

abbrev Wing (p q : ℕ) := Hear (p+q+1) × Bool

def folded (p q : ℕ) : Wing p q := (quiet false,false)

/-- In the short branch the range comparison is executed, its bit
controls only the low-wire sweeps, then it is executed again. In the
long branch the slot register rotates without this control. -/
def wing (p q : ℕ) (x : Aisle p q → Wing p q → ℝ) :
    Aisle p q → Wing p q → ℝ
  | (false,i), (s,b) =>
    let c := below (p+q) (2^p)
    let t := c.toggle id (fun j z r => x (false,j) (z,r))
    c.toggle id (Test.usingBit (stripe p q) t) i s b
  | (true,i), z => serialH (p+q) (fun j => x (true,j) z) i

theorem wing_load (x : Aisle p q → ℝ) :
    wing p q (load (folded p q) x) = load (folded p q) (rotate p q x) := by
  let c := below (p+q) (2^p)
  funext ⟨a,i⟩ ⟨s,b⟩
  cases a with
  | false =>
    have h := c.sandwich id (stripe_respects p q) (stripe_zero p q)
      (fun j => x (false,j))
    have ht := congrFun (congrFun (congrFun h i) s) b
    simp only [Test.lift,c,id_eq,stripe_eq p q x i] at ht
    simp only [wing,load,folded,Prod.mk.injEq]
    exact ht
  | true =>
    by_cases h : (s,b) = folded p q
    · simp only [wing,load,h,ite_true,rotate]
    · simp [wing,load,h,serialH_eq,Comparison.spread]

theorem rotate_zero (p q : ℕ) : rotate p q (fun _ => 0) = fun _ => 0 := by
  funext ⟨a,i⟩
  cases a <;> simp [rotate,serialH_eq,Comparison.spread]

end PathPrinting.Physical.Halo
