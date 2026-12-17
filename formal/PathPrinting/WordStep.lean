module

public import PathPrinting.BitShear
public import PathPrinting.TorusDigits

@[expose] public section
namespace PathPrinting.SeedWalk
namespace Ladder

variable {u : ℕ}

def signed (u : ℕ) (pos : Bool) :=
  if pos then gates u else (gates u).reverse

theorem signed_length (u : ℕ) (pos : Bool) : (signed u pos).length = 3*u := by
  cases pos <;> simp [signed,gates_length]

theorem signed_run (pos : Bool) (x y : ZMod (2^u)) :
    run (signed u pos) (register u y) (register u x,fun _ => false) =
      (register u (if pos then x+y else x-y),fun _ => false) := by
  cases pos with
  | true => simp [signed,run_gates,register_add]
  | false =>
    have h := run_reverse (gates u) (register u y) (register u (x-y),fun _ => false)
    rw [run_gates,← register_add,sub_add_cancel] at h
    exact h

abbrev Frame (u : ℕ) := (BitVec u × BitVec u) × Bank u

def load (x : Torus u) : Frame u := (point u x,fun _ => false)

/-- The four command bits are classical. Select the destination,
the source (one or the other coordinate) and the ladder direction.
There is a single shared carry bank, including on the stationary branch. -/
def move (c : Coin) (x : Frame u) : Frame u :=
  let k := c.2.1.val
  let p := signed u c.2.2
  if c.1 then
    if k = 0 ∨ k = 2 then
      let a := run p (if k = 0 then 1#u else x.1.2) (x.1.1,x.2)
      ((a.1,x.1.2),a.2)
    else
      let a := run p (if k = 1 then 1#u else x.1.1) (x.1.2,x.2)
      ((x.1.1,a.1),a.2)
  else x

theorem move_load (c : Coin) (x : Torus u) :
    move c (load x) = load (command u c x) := by
  rcases c with ⟨b,i,z⟩
  cases b with
  | false => rfl
  | true =>
    have ha := signed_run z x.1 (1 : ZMod (2^u))
    have hb := signed_run z x.2 (1 : ZMod (2^u))
    rw [register_one] at ha hb
    have hc := signed_run z x.1 x.2
    have hd := signed_run z x.2 x.1
    fin_cases i <;> cases z <;>
      simp [move,load,point,command,forward,ha,hb,hc,hd]

theorem undo_load (b : Bool) (i : Fin 4) (z : Bool) (x : Torus u) :
    move (b,i,!z) (load x) = load ((command u (b,i,z)).symm x) := by
  rw [move_load,inverse_command]

def block : {k : ℕ} → (Fin k → Coin) → Frame u → Frame u
  | 0, _, x => x
  | _+1, w, x => block (Fin.tail w) (move (w 0) x)

def back : {k : ℕ} → (Fin k → Coin) → Frame u → Frame u
  | 0, _, x => x
  | _+1, w, x =>
    let c := w 0
    move (c.1,c.2.1,!c.2.2) (back (Fin.tail w) x)

theorem block_load {k : ℕ} (w : Fin k → Coin) (x : Torus u) :
    block w (load x) = load (replay (command u) k w x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [block,move_load,ih,replay,Equiv.trans_apply]

theorem back_load {k : ℕ} (w : Fin k → Coin) (x : Torus u) :
    back w (load x) = load ((replay (command u) k w).symm x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [back,ih,undo_load,replay,Equiv.symm_trans_apply]

/-- Re-encode the clean two-coordinate result. The inverse executes
the commands in reverse order, with the sign bit complemented. -/
def strideStep (u k : ℕ) (w : Fin k → Coin) : Equiv.Perm (Torus u) where
  toFun x := (point u).symm (block w (load x)).1
  invFun x := (point u).symm (back w (load x)).1
  left_inv x := by simp only [block_load,back_load]; simp [load]
  right_inv x := by simp only [back_load,block_load]; simp [load]

theorem strideStep_eq (u k : ℕ) : strideStep u k = replay (command u) k := by
  funext w
  apply Equiv.ext
  intro x
  change (point u).symm (block w (load x)).1 = _
  rw [block_load]
  exact (point u).symm_apply_apply _

end Ladder
end PathPrinting.SeedWalk
