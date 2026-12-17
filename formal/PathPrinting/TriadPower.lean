module

public import PathPrinting.TriadTerm

@[expose] public section
namespace PathPrinting.Blocks.Triad

variable {k e : ℕ}

theorem forward (a : Fin e) (u : Vector k) (p : Addr e)
    (x y : Vector k) (s : Line e) (t : B) :
    run (shear false a u) p (x,y,s,t) =
      (x,y+(if p.val.testBit a.val then product x u else 0),s,t) :=
  shear_run false a u p y x s t

theorem backward (a : Fin e) (u : Vector k) (p : Addr e)
    (x y : Vector k) (s : Line e) (t : B) :
    run (shear true a u) p (x,y,s,t) =
      (x+(if p.val.testBit a.val then product y u else 0),y,s,t) :=
  shear_run true a u p x y s t

/-- Multiply into the blank bank, clear the old bank by the inverse,
then transfer the answer back, all under the same address bit. -/
def pulse (a : Fin e) (u v : Vector k) : Circuit k e :=
  shear false a u ++ shear true a v ++ shear true a (unit k) ++ shear false a (unit k)

theorem pulse_length (a : Fin e) (u v : Vector k) :
    (pulse a u v).length = 4*(rank k * rank k) := by
  simp only [pulse,List.length_append,shear_length]
  omega

theorem pulse_run (a : Fin e) (x y : F k) (hy : y ≠ 0)
    (p : Addr e) (s : Line e) (t : B) :
    run (pulse a (coords k y) (coords k y⁻¹)) p (coords k x,0,s,t) =
      (coords k (if p.val.testBit a.val then x*y else x),0,s,t) := by
  simp only [pulse,append,forward,backward]
  by_cases hp : p.val.testBit a.val = true
  · have hz (v : Vector k) : v+v = 0 := by
      simpa only [zero_add] using twice 0 v
    simp only [hp,↓reduceIte,unit_eq,product_eq,zero_add,mul_assoc,mul_inv_cancel₀ hy,
      mul_one,hz]
  · simp [hp]

/-- Increasing significance. No quantum register retains earlier powers. -/
def ladder (y v : Vector k) (e : ℕ) : (m : ℕ) → m ≤ e → Circuit k e
  | 0, _ => []
  | i+1, h =>
    let c := squares y i
    let d := squares v i
    ladder y v e i (by omega) ++ pulse ⟨i,h⟩ (fetch c) (fetch d)

theorem ladder_length (y v : Vector k) (m : ℕ) (h : m ≤ e) :
    (ladder y v e m h).length = m*(4*(rank k * rank k)) := by
  induction m with
  | zero => simp [ladder]
  | succ i ih => rw [ladder,List.length_append,pulse_length,ih,Nat.succ_mul i]

theorem limb (p i : ℕ) :
    p % 2^(i+1) = if p.testBit i then p % 2^i + 2^i else p % 2^i := by
  rw [pow_succ,Nat.mod_mul,Nat.testBit_eq_decide_div_mod_eq]
  by_cases hp : p / 2^i % 2 = 1
  · simp [hp]
  · simp [show p / 2^i % 2 = 0 by omega]

theorem ladder_run (x y : F k) (hy : y ≠ 0) (p : Addr e) (s : Line e) (t : B)
    (m : ℕ) (hm : m ≤ e) :
    run (ladder (coords k y) (coords k y⁻¹) e m hm) p (coords k x,0,s,t) =
      (coords k (x*y^(p.val % 2^m)),0,s,t) := by
  induction m with
  | zero => simp [ladder,run,Nat.mod_one]
  | succ i ih =>
    rw [ladder,append,ih,← square,← square,square_eq,square_eq,inv_pow,
      pulse_run _ _ _ (pow_ne_zero _ hy),limb]
    by_cases hp : p.val.testBit i = true <;> simp [hp,pow_add,mul_assoc]

end PathPrinting.Blocks.Triad
