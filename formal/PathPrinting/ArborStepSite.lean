module

public import PathPrinting.ArborCountPlug
public import PathPrinting.ArborBorn

@[expose] public section
namespace PathPrinting.Forest.Arbor

def numericNames (n : ℕ) : ℕ := Direction.width n

def numericTags (n a : ℕ) : ℕ := SeedWalk.trials (Direction.confidence n (a+3))

def numericRows (n a : ℕ) : ℕ := listSize n (a+3)

def numericN (n : ℕ) : ℕ := 2^baseLog n

theorem numericNames_eq (n : ℕ) : numericNames n = Direction.width n := rfl

theorem numericTags_eq (n a : ℕ) :
    numericTags n a = SeedWalk.trials (Direction.confidence n (a+3)) := rfl

theorem numericRows_eq (n a : ℕ) : numericRows n a = listSize n (a+3) := rfl

theorem numericN_eq (n : ℕ) : numericN n = 2^baseLog n := rfl

/-- Sum of the uniform seat capacities, without visiting the seats. -/
def massSeats (n D : ℕ) : ℕ := n * slotCapacity D

theorem massSeats_eq (n D : ℕ) : massSeats n D = ∑ v, seats n D v := by
  simp only [massSeats,seats,Finset.sum_const,Finset.card_univ,smul_eq_mul,Fintype.card_fin]

/-- The site dimensions use the clamped level and a supplied total
capacity. Neither the seed tapes nor a sum over capacities is evaluated. -/
def deviceStep {V : Type} [Fintype V] {a : ℕ}
    (_b : Setup V) (c : V → ℕ) (u : Site V a) (mass : ℕ) (_hm : mass = ∑ v, c v)
    (P : Sym2 V → Bool) : Search (⊤ : SimpleGraph V) :=
  let n := Fintype.card V
  let j := baseLog n
  let B := startLog n (a+3) u.T
  let m := (B+j-1)/j
  let H := numericN n ^ 6 * Forest.scale B j (min u.i m)
  let d := Nat.clog 2 H
  ⟨u.x,c,d,componentIndex n d mass,P⟩

theorem deviceStep_eq {V : Type} [Fintype V] {a : ℕ}
    (b : Setup V) (c : V → ℕ) (u : Site V a) (mass : ℕ) (hm : mass = ∑ v, c v)
    (P : Sym2 V → Bool) : deviceStep b c u mass hm P = spec b c u P := by
  subst mass
  rfl

end PathPrinting.Forest.Arbor
