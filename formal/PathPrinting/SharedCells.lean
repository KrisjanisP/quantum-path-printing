module

public import PathPrinting.SharedLog

@[expose] public section
namespace PathPrinting.Timer

abbrev Cell (m : ℕ) := Fin (m+1) × Bool

structure Registers (m b : ℕ) where
  now : Fin (m+1)
  limit : Fin (m+1)
  stack : Fin b → Cell m

def Registers.set {m b : ℕ} (s : Registers m b) (t : ℕ) : Registers m b :=
  {s with now := ⟨min t m, by omega⟩}

/-- The entry cost has already been paid. -/
def Registers.push {m b : ℕ} (s : Registers m b) (w : ℕ) : Registers m (b+1) :=
  { now := s.now
    limit := ⟨min m (s.now.val + min w (s.limit.val - s.now.val)), by omega⟩
    stack := Fin.cons (s.limit, decide (w ≤ s.limit.val - s.now.val)) s.stack }

def Registers.pop {m b : ℕ} (s : Registers m (b+1)) : Registers m b × Bool :=
  ({ now := s.now, limit := (s.stack 0).1, stack := Fin.tail s.stack }, (s.stack 0).2)

theorem Registers.pop_set {m b : ℕ} (s : Registers m b) (w t : ℕ) :
    ((s.push w).set t).pop = (s.set t, decide (w ≤ s.limit.val-s.now.val)) := by
  simp [Registers.pop, Registers.set, Registers.push, Fin.tail_cons]

abbrev Store (m d : ℕ) := Fin (m+1) × Fin (m+1) × (Fin d → Option (Cell m))

def Registers.pack {m b d : ℕ} (s : Registers m b) (_h : b ≤ d) : Store m d :=
  (s.now, s.limit, fun i => if hi : i.val < b then some (s.stack ⟨i.val, hi⟩) else none)

def unpack {d m : ℕ} (b : ℕ) (h : b ≤ d) (v : Store m d) : Registers m b :=
  { now := v.1, limit := v.2.1
    stack := fun i => (v.2.2 ⟨i.val, lt_of_lt_of_le i.isLt h⟩).getD (⟨0, by omega⟩, false) }

theorem unpack_pack {m b d : ℕ} (s : Registers m b) (h : b ≤ d) :
    unpack b h (s.pack h) = s := by
  cases s with
  | mk now limit stack =>
    simp [unpack, Registers.pack]

theorem store_card {m d w : ℕ} (hm : m < 2^w) :
    Fintype.card (Store m d) ≤ 2^(2*w+d*(w+2)) := by
  have hc : (m+1)*2+1 ≤ 2^(w+2) := by rw [pow_add]; omega
  simp only [Store,Cell,Fintype.card_prod,Fintype.card_fin,Fintype.card_fun,
    Fintype.card_option,Fintype.card_bool]
  rw [← Nat.mul_assoc,pow_add,two_mul,pow_add,Nat.mul_comm d,pow_mul]
  exact Nat.mul_le_mul (Nat.mul_le_mul hm hm) (Nat.pow_le_pow_left hc _)

end PathPrinting.Timer
