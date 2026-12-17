module

public import PathPrinting.BitPrice
public import PathPrinting.IntegerLayer

@[expose] public section
namespace PathPrinting.Bits

open Comparison

/-- Fixed descending schedule. Each slice writes the numerator just
before its use in a quantum layer. No list of numerators is retained. -/
inductive Chain (b : ℕ) : ℕ → Type
  | nil : Chain b 0
  | next {k : ℕ} (q : Slice b) (tail : Chain b k) : Chain b (k+1)

variable {b k : ℕ}

def Chain.Valid : {k : ℕ} → Chain b k → Bool → Prop
  | _, .nil, _ => True
  | i+1, .next q p, src => q.Valid i src ∧ p.Valid q.out

def Chain.cost : {k : ℕ} → Chain b k → ℕ
  | _, .nil => 0
  | _, .next q p => q.code.length + p.cost

theorem chain_exists (b k : ℕ) (src : Bool) : ∃ p : Chain b k, p.Valid src := by
  induction k generalizing src with
  | zero => exact ⟨.nil,trivial⟩
  | succ k ih =>
    obtain ⟨q,hq⟩ := serial_stage b k src
    obtain ⟨p,hp⟩ := ih q.out
    exact ⟨.next q p,hq,hp⟩

theorem Chain.Valid.cost_le {p : Chain b k} {src : Bool} (hp : p.Valid src) :
    p.cost ≤ k * stagePrice b k := by
  induction p generalizing src with
  | nil => simp [cost]
  | @next k q p ih =>
    have hm : stagePrice b k ≤ stagePrice b (k+1) := by
      unfold stagePrice stageDepth
      exact Nat.mul_le_mul_right _ (Nat.add_le_add_right
        (Nat.mul_le_mul_right _ (by omega)) _)
    rw [cost,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ((ih hp.2).trans (Nat.mul_le_mul_left _ hm)) (hp.1.1.trans hm)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Run all classical writes, apply a stage with the current output
word and continue with the same pair of buffers. The failed slice
is frozen, just as in `Comparison.circuit`. -/
noncomputable def Chain.evolve (U : H →L[ℝ] H) :
    {k : ℕ} → Chain b k → Memory b → (Wave b k H →ₗ[ℝ] Wave b k H)
  | _, .nil, _ => LinearMap.id
  | i+1, .next q p, m =>
    let m' := q.code.run m
    let a := (wordAt (m' q.out) 1).toNat
    stack (branch b a i U true) ((p.evolve U m').comp (branch b a i U false))

theorem Chain.Valid.evolve_eq {p : Chain b k} {src : Bool} (hp : p.Valid src)
    (s : ClockIn b) (m : Memory b) (hm : Loaded s src m) (U : H →L[ℝ] H) :
    p.evolve U m = circuit b (1-1/(s.val:ℝ)) U k := by
  induction p generalizing src m with
  | nil => rfl
  | @next i q p ih =>
    obtain ⟨hload,ha⟩ := hp.1.2 s m hm
    rw [Chain.evolve,Comparison.circuit]
    rw [ha,integerThreshold_eq _ _ s.property.1, ih hp.2 (q.code.run m) hload]

end PathPrinting.Bits
