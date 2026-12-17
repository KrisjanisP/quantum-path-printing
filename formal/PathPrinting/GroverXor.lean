module

public import PathPrinting.GroverSearch
public import PathPrinting.QueryLengths

@[expose] public section
noncomputable section
namespace PathPrinting.Grover
open Physical

/-- Local routing and decoding, fixed separately from the reply oracle.
The decoder can ignore the response to a dummy address. -/
structure Router (V A : Type) (n w : ℕ) where
  addr : Fin n → A
  decode : Fin n → Word w → Option V

abbrev Wave (n w : ℕ) := Fin n → Word w → ℝ

namespace Router
variable {V A : Type} {n w : ℕ} (R : Router V A n w) (O : A → Word w)

def answer (i : Fin n) := R.decode i (O (R.addr i))
def marks (f : V → Bool) (i : Fin n) := (R.answer O i).any f

def attach (i : Fin n) (y : Word w) : Attached A (Fin n) w 0 0 :=
  (((i,zero 0),y,fun _ => zero w),R.addr i)

/-- One ordinary address XOR. Its action and count are taken from the
same execution, on a superposition or at a measured index. -/
def lookup : ℕ × (Fin n → Word w → Word w) :=
  let t := Script.run ([.call none] : Script A (Fin n) w 0 0) O
  (t.1,fun i y => (t.2.2 true (R.attach i y)).1.2.1)

theorem lookup_act (i : Fin n) (y : Word w) :
    (Script.run ([.call none] : Script A (Fin n) w 0 0) O).2.2 true (R.attach i y) =
      R.attach i (xorWord y (O (R.addr i))) := rfl

theorem lookup_eq :
    R.lookup O = (1,fun i y => xorWord y (O (R.addr i))) := rfl

def fetch (i : Fin n) : Option V × ℕ :=
  let t := R.lookup O
  (R.decode i (t.2 i (zero w)),t.1)

theorem fetch_eq (i : Fin n) : R.fetch O i = (R.answer O i,1) := by
  simp only [fetch,lookup_eq,xor_empty,answer]

/-- The reply register undergoes the involutive XOR permutation; this
is a pullback on all amplitudes, including nonempty reply sectors. -/
def load (x : Wave n w) : ℕ × Wave n w :=
  let t := R.lookup O
  (t.1,fun i y => x i (t.2 i y))

def sign (f : V → Bool) (x : Wave n w) : Wave n w :=
  fun i y => if (R.decode i y).any f then -x i y else x i y

def spread (x : Wave n w) : Wave n w :=
  fun i y => diffuse (fun k => x k y) i

def blank (v : Fin n → ℝ) : Wave n w :=
  fun i y => if y = zero w then v i else 0

def roundTrip (f : V → Bool) (x : Wave n w) : ℕ × Wave n w :=
  let t := R.load O x
  let u := R.load O (R.sign f t.2)
  (t.1+u.1,spread u.2)

theorem clean_sign (f : V → Bool) (v : Fin n → ℝ) :
    R.load O (R.sign f (R.load O (blank v)).2) = (1,blank (phase (R.marks O f) v)) := by
  refine Prod.ext rfl ?_
  funext i y
  simp only [load,lookup_eq,sign,blank,xor_cancel,phase,marks,answer]
  by_cases h : y = zero w
  · simp [h,xor_empty]
    rfl
  · simp [h]

theorem spread_blank (v : Fin n → ℝ) :
    spread (blank v : Wave n w) = blank (diffuse v) := by
  funext i y
  by_cases h : y = zero w <;> simp [spread,blank,h,diffuse]

theorem roundTrip_eq (f : V → Bool) (v : Fin n → ℝ) :
    R.roundTrip O f (blank v) = (2,blank (diffuse (phase (R.marks O f) v))) := by
  simp only [roundTrip,clean_sign,spread_blank]
  rfl

/-- The counter is an observation of each executed round. -/
def evolve (f : V → Bool) : ℕ → ℕ × Wave n w
  | 0 => (0,blank (fun _ => 1))
  | j+1 =>
    let a := evolve f j
    let b := R.roundTrip O f a.2
    (a.1+b.1,b.2)

theorem evolve_eq (f : V → Bool) (j : ℕ) :
    R.evolve O f j = (2*j,blank (vector (R.marks O f) j)) := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [evolve,ih,roundTrip_eq,vector,Nat.mul_succ]

end Router
end PathPrinting.Grover
