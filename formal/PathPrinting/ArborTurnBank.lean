module

public import PathPrinting.ArborSweepBit
public import PathPrinting.ArborHaloBank

@[expose] public section
noncomputable section
namespace PathPrinting.Physical.Halo
open Forest

open scoped Classical

variable {N n d p q r l : ℕ}

abbrev Foyer (N p q d r l : ℕ) := Mid N d r l (p+q) × Wing p q
abbrev Booth (d : ℕ) := PinPhase.Bank d × Bool

theorem registers (N p q d r l : ℕ) :
    Fintype.card (Foyer N p q d r l × Booth d) = Fintype.card (Bank N p q d r l) := by
  have hw : Fintype.card (Word 6) = 2^6 := by simp [Word]
  unfold Foyer Mid Wing Booth Bank
  simp only [hw,Fintype.card_prod,Fintype.card_bool]
  ring

def still (N p q d r l : ℕ) : Foyer N p q d r l :=
  (rest N d r l (p+q),folded p q)

def sideH (x : Aisle p q → Foyer N p q d r l → ℝ) (i : Aisle p q) (y : Foyer N p q d r l) :=
  wing p q (fun k z => x k (y.1,z)) i y.2

theorem sideH_load (N d r l : ℕ) (x : Aisle p q → ℝ) :
    sideH (load (still N p q d r l) x) = load (still N p q d r l) (rotate p q x) := by
  funext i ⟨y,z⟩
  by_cases hy : y = rest N d r l (p+q)
  · subst y
    simp only [sideH,load,still,Prod.mk.injEq,true_and]
    exact congrFun (congrFun (wing_load x) i) z
  · have h := congrFun (congrFun (wing_load (p := p) (q := q) (fun _ => 0)) i) z
    have e : load (folded p q) (fun _ : Aisle p q => (0:ℝ)) = fun _ _ => 0 := by
      funext a b
      simp [load]
    rw [rotate_zero,e] at h
    simpa only [sideH,load,still,Prod.mk.injEq,hy,false_and,ite_false] using h

variable (n : ℕ) (f : TagFields N) (v : Fin (2^Nat.clog 2 N)) (dst : Word d)
  (ys : Replies r l) (on : Bool)

def pivot (x : Aisle p q → Foyer N p q d r l → ℝ)
    (i : Aisle p q) (y : Foyer N p q d r l) :=
  (center n f p v dst ys i.2).apply (negateSwap on) (fun b z => x (b,i.2) (z,y.2)) i.1 y.1

def armed (p : ℕ) :=
  on && silent dst ys && (below (Nat.clog 2 N) n).bit v && !(targets N f p).bit v

theorem pivot_load (x : Aisle p q → ℝ) :
    pivot n f v dst ys on (load (still N p q d r l) x) =
      load (still N p q d r l) (middle p q (armed n f v dst ys on p) x) := by
  funext ⟨j,i⟩ ⟨y,z⟩
  by_cases hy : y = rest N d r l (p+q)
  · subst y
    simp only [pivot,center_apply,middle,armed,load,still,Prod.mk.injEq,true_and]
    split <;> split <;> simp_all
  · simp only [pivot,Latch.apply_eq,negateSwap,load,still,Prod.mk.injEq,hy,false_and,ite_false,
      neg_zero,ite_self]

/-- Both Hadamard sweeps reuse the same range bit. The intermediate
operation uses the other four local controls but never changes their inputs. -/
def cavity (x : Aisle p q → Foyer N p q d r l → ℝ) :=
  sideH (pivot n f v dst ys on (sideH x))

theorem cavity_load (x : Aisle p q → ℝ) :
    cavity n f v dst ys on (load (still N p q d r l) x) =
      load (still N p q d r l) (reflect p q (armed n f v dst ys on p) x) := by
  rw [cavity,sideH_load,pivot_load,sideH_load,reflect]

end PathPrinting.Physical.Halo
