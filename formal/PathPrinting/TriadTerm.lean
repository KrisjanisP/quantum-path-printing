module

public import PathPrinting.TriadGates

@[expose] public section
namespace PathPrinting.Blocks.Triad

variable {k e m : ℕ}

def array (f : Fin m → Circuit k e) := (List.ofFn f).flatten

theorem array_length (f : Fin m → Circuit k e) {n : ℕ} (h : ∀ i, (f i).length = n) :
    (array f).length = m*n := by
  induction m with
  | zero => simp [array]
  | succ m ih =>
    rw [array,List.ofFn_succ,List.flatten_cons,List.length_append,← array,h,
      ih _ (fun i => h i.succ),Nat.succ_mul,add_comm]

/-- x denotes the target bank, whichever direction is used. -/
def pose (d : Bool) (x y : Vector k) (s : Line e) (t : B) : State k e :=
  if d then (x,y,s,t) else (y,x,s,t)

theorem array_sum (f : Fin m → Circuit k e) (p : Addr e) (d : Bool)
    (x y : Vector k) (s : Line e) (t : B) (v : Fin m → Vector k)
    (h : ∀ i a, run (f i) p (pose d a y s t) = pose d (a+v i) y s t) :
    run (array f) p (pose d x y s t) = pose d (x+∑ i, v i) y s t := by
  induction m generalizing x with
  | zero => simp [array,run]
  | succ m ih =>
    rw [array,List.ofFn_succ,List.flatten_cons,append,h,← array,
      ih _ _ (fun i => v i.succ) (fun i => h i.succ),Fin.sum_univ_succ,add_assoc]

theorem distribute (x : Vector k) : ∑ i : Tap k, x i • delta k i.val = x := by
  funext j
  simp [Finset.sum_apply,Pi.smul_apply,delta,smul_eq_mul,← Fin.ext_iff]

def load (e : ℕ) (u : Vector k) : Circuit k e := array fun i => [.load i (u i)]

theorem load_length (e : ℕ) (u : Vector k) : (load e u).length = rank k := by
  rw [load,array_length _ (n := 1) (fun _ => rfl),mul_one]

theorem load_run (u : Vector k) (p : Addr e) (x y : Vector k) (s : Line e) (t : B) :
    run (load e u) p (x,y,s,t) = (x+u,y,s,t) := by
  have h := array_sum (fun i : Tap k => [.load i (u i)]) p true x y s t
    (fun i => u i • delta k i.val) (fun _ _ => rfl)
  rw [distribute] at h
  exact h

def row (d : Bool) (a : Fin e) (i : Tap k) (v : Vector k) : Circuit k e :=
  array fun j => [.push d a i j (v j)]

theorem row_run (d : Bool) (a : Fin e) (i : Tap k) (v : Vector k) (p : Addr e)
    (x y : Vector k) (s : Line e) (t : B) :
    run (row d a i v) p (pose d x y s t) =
      pose d (x+(if p.val.testBit a.val then y i • v else 0)) y s t := by
  let w : Vector k := if p.val.testBit a.val then y i • v else 0
  change _ = pose d (x+w) y s t
  have h := array_sum (fun j => [.push d a i j (v j)]) p d x y s t
    (fun j => w j • delta k j.val)
  rw [distribute] at h
  apply h
  intro j u
  cases d <;> by_cases hp : p.val.testBit a.val = true <;>
    simp [run,Gate.act,pose,hp,w]

def shear (d : Bool) (a : Fin e) (u : Vector k) : Circuit k e :=
  array fun i => row d a i (column u i)

theorem shear_length (d : Bool) (a : Fin e) (u : Vector k) :
    (shear d a u).length = rank k * rank k := by
  apply array_length
  intro i
  rw [row,array_length _ (n := 1) (fun _ => rfl),mul_one]

theorem shear_run (d : Bool) (a : Fin e) (u : Vector k) (p : Addr e)
    (x y : Vector k) (s : Line e) (t : B) :
    run (shear d a u) p (pose d x y s t) =
      pose d (x+(if p.val.testBit a.val then product y u else 0)) y s t := by
  have h := array_sum (fun i => row d a i (column u i)) p d x y s t
    (fun i => if p.val.testBit a.val then y i • column u i else 0)
    (fun i z => row_run d a i (column u i) p z y s t)
  by_cases hp : p.val.testBit a.val = true <;> simpa [shear,hp,product] using h

end PathPrinting.Blocks.Triad
