module

public import PathPrinting.TriadTable

@[expose] public section
namespace PathPrinting.Blocks.Triad

abbrev B := ZMod 2
abbrev Tap (k : ℕ) := Fin (rank k)
abbrev Addr (e : ℕ) := Fin (2^e)
abbrev Line (e : ℕ) := Fin (e+1) → B
abbrev State (k e : ℕ) := Vector k × Vector k × Line e × B

/-- x and y are separate banks. A push adds one source bit into
one target bit under one read-only address control. The coefficients
are literal bits of the gate list, computed from the classical seed.
The line handles a zero multiplier, including exponent zero. -/
inductive Gate (k e : ℕ)
  | load (i : Tap k) (v : B)
  | push (dir : Bool) (a : Fin e) (src dst : Tap k) (v : B)
  | emit
  | start
  | climb (a : Fin e)
  | finish (v : B)

variable {k e : ℕ}

def Gate.act (p : Addr e) : Gate k e → State k e → State k e
  | .load i v, (x,y,s,t) => (x+v • delta k i.val,y,s,t)
  | .push true a i j v, (x,y,s,t) =>
    (x+(if p.val.testBit a.val then (y i*v) • delta k j.val else 0),y,s,t)
  | .push false a i j v, (x,y,s,t) =>
    (x,y+(if p.val.testBit a.val then (x i*v) • delta k j.val else 0),s,t)
  | .emit, (x,y,s,t) => (x,y,s,t+x (zeroTap k))
  | .start, (x,y,s,t) => (x,y,Function.update s 0 (s 0+1),t)
  | .climb a, (x,y,s,t) =>
    (x,y,Function.update s a.succ
      (s a.succ+(if p.val.testBit a.val then 0 else s a.castSucc)),t)
  | .finish v, (x,y,s,t) => (x,y,s,t+s (Fin.last e)*v)

theorem twice (x y : Vector k) : x+y+y = x := by
  funext i
  simp only [Pi.add_apply,add_assoc,CharTwo.add_self_eq_zero,add_zero]

theorem restore (s : Line e) (j : Fin (e+1)) (v : B) :
    Function.update (Function.update s j (s j+v)) j (s j+v+v) = s := by
  rw [add_assoc,CharTwo.add_self_eq_zero,add_zero,Function.update_idem,Function.update_eq_self]

theorem Gate.involutive (g : Gate k e) (p : Addr e) : Function.Involutive (g.act p) := by
  rintro ⟨x,y,s,t⟩
  cases g with
  | load => simp only [Gate.act,twice]
  | push dir => cases dir <;> simp only [Gate.act,twice]
  | emit | finish => simp only [Gate.act,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  | start => simp only [Gate.act,Function.update_self,restore]
  | climb a =>
    have h : a.castSucc ≠ a.succ := by intro he; simpa using congrArg Fin.val he
    simp only [Gate.act,Function.update_self,Function.update_of_ne h,restore]

abbrev Circuit (k e : ℕ) := List (Gate k e)

def run (l : Circuit k e) (p : Addr e) (s : State k e) :=
  l.foldl (fun w g => g.act p w) s

theorem append (l r : Circuit k e) (p : Addr e) (s : State k e) :
    run (l++r) p s = run r p (run l p s) := List.foldl_append

theorem undo (l : Circuit k e) (p : Addr e) (s : State k e) :
    run l.reverse p (run l p s) = s := by
  induction l generalizing s with
  | nil => rfl
  | cons g l ih =>
    rw [List.reverse_cons,append]
    change (g.act p) (run l.reverse p (run l p (g.act p s))) = s
    rw [ih]
    exact g.involutive p s

def perm (l : Circuit k e) (p : Addr e) : Equiv.Perm (State k e) where
  toFun := run l p
  invFun := run l.reverse p
  left_inv := undo l p
  right_inv s := by simpa using undo l.reverse p s

theorem states (k e : ℕ) :
    Fintype.card (Addr e × State k e) = 2^(e+(rank k+(rank k+(e+1+1)))) := by
  simp only [Addr,State,Line,Vector,B,Fintype.card_prod,Fintype.card_pi_const,ZMod.card,
    Fintype.card_fin,pow_add,pow_one]

end PathPrinting.Blocks.Triad
