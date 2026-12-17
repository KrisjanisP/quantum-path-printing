module

public import PathPrinting.TriadPower
public import PathPrinting.TriadSlide

@[expose] public section
namespace PathPrinting.Blocks.Triad

variable {k e : ℕ}

def forwardList (x y : Vector k) (e : ℕ) : Circuit k e :=
  let v := back y (rank k-1)
  load e x ++ ladder y (fetch v) e e le_rfl

theorem forward_run (x y : F k) (hy : y ≠ 0) (p : Addr e) (t : B) :
    run (forwardList (coords k x) (coords k y) e) p (0,0,0,t) =
      (coords k (x*y^p.val),0,0,t) := by
  rw [forwardList,append,load_run,zero_add,← inverse,inverse_eq _ hy,ladder_run _ _ hy,
    Nat.mod_eq_of_lt p.isLt]

/-- Generate a list from classical data only. Its address controls
are taps, so the very same list acts at all exponents. -/
def evaluate (x y : Vector k) (e : ℕ) : Circuit k e :=
  if y = 0 then zeroCircuit k e (x (zeroTap k))
  else
    let l := forwardList x y e
    l ++ [.emit] ++ l.reverse

def price (k e : ℕ) := 2*(rank k + e*(4*(rank k*rank k)))+1

theorem length_le (x y : Vector k) (e : ℕ) : (evaluate x y e).length ≤ price k e := by
  rw [evaluate,price]
  split
  · rw [zero_length]
    have hr := rank_pos k
    have he := Nat.le_mul_of_pos_right e (by positivity : 0 < 4*(rank k*rank k))
    omega
  · simp only [List.length_append,List.length_reverse,List.length_singleton,
      forwardList,load_length,ladder_length]
    omega

theorem evaluate_run (x y : F k) (p : Addr e) (t : B) :
    run (evaluate (coords k x) (coords k y) e) p (0,0,0,t) =
      (0,0,0,t+coords k (x*y^p.val) (zeroTap k)) := by
  by_cases hy : y = 0
  · subst y
    rw [evaluate,map_zero,ite_eq_left rfl,zero_run]
    by_cases h : p.val = 0
    · simp [h]
    · simp [h,zero_pow h]
  · have hh : coords k y ≠ 0 := (map_ne_zero_iff _ (coords k).injective).mpr hy
    rw [evaluate,ite_eq_right hh,append,append,forward_run _ _ hy]
    change run _ p (coords k (x*y^p.val),0,0,t+coords k (x*y^p.val) (zeroTap k)) = _
    rw [← forward_run x y hy p _,undo]

def first (k : ℕ) (z : Seed k) : Vector k := fun i => digit (z (Fin.castAdd (rank k) i))
def second (k : ℕ) (z : Seed k) : Vector k := fun i => digit (z (Fin.natAdd (rank k) i))
def circuit (k e : ℕ) (z : Seed k) : Circuit k e := evaluate (first k z) (second k z) e

noncomputable def answer (k : ℕ) (z : Seed k) (i : ℕ) : B :=
  coords k ((decode k z).1*(decode k z).2^i) (zeroTap k)

theorem circuit_run (k : ℕ) (z : Seed k) (p : Addr e) (t : B) :
    run (circuit k e z) p (0,0,0,t) = (0,0,0,t+answer k z p.val) := by
  have hx : first k z = coords k (decode k z).1 := funext fun i => (decode_left k z i).symm
  have hy : second k z = coords k (decode k z).2 := funext fun i => (decode_right k z i).symm
  rw [circuit,hx,hy,evaluate_run]
  rfl

end PathPrinting.Blocks.Triad
