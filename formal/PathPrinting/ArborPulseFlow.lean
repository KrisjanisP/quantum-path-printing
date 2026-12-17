module

public import PathPrinting.ArborPulse

@[expose] public section
namespace PathPrinting.Bits.immediate

/-- The next stage is `stages - 1`; zero stages means halt. -/
structure Cursor (b k : ℕ) where
  stages : Fin (k+1)
  remaining : Fin (k+1)
  power : BitVec (width b)

def Cursor.equiv (b k : ℕ) :
    Cursor b k ≃ Fin (k+1) × Fin (k+1) × Fin (2^width b) where
  toFun c := (c.stages, c.remaining, c.power.toFin)
  invFun v := ⟨v.1, v.2.1, BitVec.ofFin v.2.2⟩
  left_inv c := by cases c; simp only [BitVec.ofFin_toFin]
  right_inv v := by rcases v with ⟨a, f, x⟩; rfl

instance (b k : ℕ) : Fintype (Cursor b k) :=
  Fintype.ofEquiv _ (Cursor.equiv b k).symm

theorem cursor_card (b k : ℕ) :
    Fintype.card (Cursor b k) ≤ 2^(2*(k+1)+width b) := by
  rw [Fintype.card_congr (Cursor.equiv b k)]
  simp only [Fintype.card_prod, Fintype.card_fin]
  rw [two_mul, pow_add 2 ((k+1)+(k+1)), pow_add, pow_add, Nat.mul_assoc]
  have h : k+1 ≤ 2^(k+1) := Nat.le_of_lt Nat.lt_two_pow_self
  exact Nat.mul_le_mul h (Nat.mul_le_mul h (Nat.le_refl _))

def restart {b k : ℕ} (s : ClockIn b) (n : ℕ) (hn : n ≤ k) :
    Cursor b k :=
  ⟨⟨n, by omega⟩, ⟨n-1, by omega⟩, initPower b s⟩

def start {b : ℕ} (s : ClockIn b) (k : ℕ) : Cursor b k :=
  restart s k (Nat.le_refl _)

inductive Tick (b k : ℕ) where
  | halt
  | square (next : Cursor b k)
  | emit (out : ℕ × BitVec (width b)) (next : Cursor b k)

/-- One square or one emission per nonhalting transition, using word operations. -/
def step {b k : ℕ} (s : ClockIn b) : Cursor b k → Tick b k
  | ⟨⟨0, _⟩, _, _⟩ => .halt
  | ⟨⟨i+1, hi⟩, ⟨0, _⟩, x⟩ =>
      .emit (i, (x <<< b) / (base b + x)) (restart s i (by omega))
  | ⟨⟨i+1, hi⟩, ⟨f+1, hf⟩, x⟩ =>
      .square ⟨⟨i+1, hi⟩, ⟨f, by omega⟩, (x*x) >>> b⟩

/-- Observer only: collect emissions on halt, or return `none` on timeout.
Recognizing an already halted cursor does not consume fuel. -/
def trace {b k : ℕ} (s : ClockIn b) :
    ℕ → Cursor b k → Option (List (ℕ × BitVec (width b)))
  | 0, c => if c.stages.val = 0 then some [] else none
  | fuel+1, c =>
      match step s c with
      | .halt => some []
      | .square next => trace s fuel next
      | .emit out next => (trace s fuel next).map (out :: ·)

private def active {b k : ℕ} (i f : ℕ) (hi : i+1 ≤ k) (hf : f ≤ i)
    (x : BitVec (width b)) : Cursor b k :=
  ⟨⟨i+1, by omega⟩, ⟨f, by omega⟩, x⟩

private theorem trace_active {b k : ℕ} (s : ClockIn b) (i f m : ℕ)
    (hi : i+1 ≤ k) (hf : f ≤ i) :
    trace s (m+f+1) (active i f hi hf (roll s (i-f))) =
      (trace s m (restart s i (Nat.le_trans (Nat.le_succ i) hi))).map
        ((i, threshold b i s) :: ·) := by
  induction f with
  | zero =>
      rw [Nat.sub_zero]
      change (trace s m (restart s i (Nat.le_trans (Nat.le_succ i) hi))).map
        ((i, (roll s i <<< b) / (base b + roll s i)) :: ·) = _
      rw [roll_eq]
      rfl
  | succ f ih =>
      have hnext : ((roll s (i-(f+1))) * (roll s (i-(f+1)))) >>> b = roll s (i-f) := by
        have he : i-f = (i-(f+1))+1 := by omega
        conv_rhs => rw [he, roll, Function.iterate_succ_apply']
        rfl
      change trace s (m+f+1) (active i f hi (by omega)
        ((roll s (i-(f+1)) * roll s (i-(f+1))) >>> b)) = _
      rw [hnext]
      exact ih (by omega)

private theorem trace_restart {b k : ℕ} (s : ClockIn b) (n : ℕ) (hn : n ≤ k)
    (fuel : ℕ) (h : n*(n+1) ≤ fuel) :
    trace s fuel (restart s n hn) =
      some ((List.range n).reverse.map fun i => (i, threshold b i s)) := by
  induction n generalizing fuel with
  | zero => cases fuel <;> rfl
  | succ i ih =>
      have he : (i+1)*(i+1+1) = i*(i+1) + 2*(i+1) := by ring
      have hrest : i*(i+1) ≤ fuel-(i+1) := by omega
      let m := fuel-(i+1)
      have hsplit : fuel = m+i+1 := by dsimp [m]; omega
      have hstarting : restart s (i+1) hn = active i i hn (Nat.le_refl _) (roll s (i-i)) := by
        rw [Nat.sub_self]
        rfl
      rw [hsplit, hstarting, trace_active, ih (by omega) m hrest]
      simp [List.range_succ]

/-- From `start`, the observer halts with exactly the `k` thresholds for
stages `k-1` down to zero. This fuel counts transitions, not bit operations. -/
theorem trace_start {b : ℕ} (s : ClockIn b) (k : ℕ) :
    trace s (k*(k+1)) (start s k) =
      some ((List.range k).reverse.map fun i => (i, threshold b i s)) :=
  trace_restart s k (Nat.le_refl _) _ (Nat.le_refl _)

end PathPrinting.Bits.immediate
