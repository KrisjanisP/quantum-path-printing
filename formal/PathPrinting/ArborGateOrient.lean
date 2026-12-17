module

public import PathPrinting.ArborGatePins
public import PathPrinting.ArborGateView

@[expose] public section
namespace PathPrinting.Physical.LocalBit
open Blocks.Triad Forest

variable {u : ℕ}

abbrev Ends (u : ℕ) := Fin u ⊕ Fin u

def ends {u : ℕ} (v : Blocks.Triad.Names u) := glue (binaryWord v.1) (binaryWord v.2)

def orderGate : TurnGate u → Gate (Ends u) (Rail u)
  | .step i =>
    ⟨.inl i.succ,
      ⟨![.input (.inl i),.input (.inr i),.work (.inl i.castSucc),.low,.low],
        fun y => if y 0 then (!y 1 || y 2) else (!y 1 && y 2)⟩,
      by
        have h : (Source.work (.inl i.castSucc) : Source (Ends u) (Rail u)) ≠
            .work (.inl i.succ) := by
          intro he
          have hh := congrArg Fin.val (Sum.inl.inj (Source.work.inj he))
          simp at hh
        intro k
        fin_cases k <;> first | exact h | simp⟩
  | .copy =>
    Gate.unary (.inr ()) (.work (.inl (Fin.last u))) id (by simp)

theorem order_act (v : Names u) (g : TurnGate u) (z : Hear u) :
    (orderGate g).act (ends v) (rail _ z) =
      rail _ (Blocks.Triad.listen v.2 (Blocks.Triad.specialize v.1 g) z) := by
  cases g with
  | step i =>
    rw [step_tap, ← ripple_act]
    rfl
  | copy => exact ripple_act v.2 .copy z

/-- Read the low or high endpoint of the oriented pair, or zero above it. -/
def endSrc (u : ℕ) (b : Bool) (i : ℕ) : Option (Ends u) :=
  if h : i < u then
    some (if b then .inr ⟨i,h⟩ else .inl ⟨i,h⟩)
  else if h : i-u < u then
    some (if b then .inl ⟨i-u,h⟩ else .inr ⟨i-u,h⟩)
  else none

private theorem endSrc_bit (v : Names u) (b : Bool) (i : ℕ) :
    ((endSrc u b i).map (ends v)).getD false =
      if i < u then (side v b).1.val.testBit i
      else (side v b).2.val.testBit (i-u) := by
  by_cases hlo : i < u
  · cases b <;> simp [endSrc, hlo, ends, side, glue, binaryWord]
  · by_cases hhi : i-u < u
    · cases b <;> simp [endSrc, hlo, hhi, ends, side, glue, binaryWord]
    · have hpad (x : Fin (2^u)) : x.val.testBit (i-u) = false :=
        Nat.testBit_lt_two_pow
          (x.isLt.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hhi)))
      simp [endSrc, hlo, hhi, hpad]

theorem pair_src (n : ℕ) (v : Names (Nat.clog 2 n)) (b : Bool)
    (i : Fin (2*Nat.clog 2 n)) :
    ((endSrc (Nat.clog 2 n) b i.val).map (ends v)).getD false =
      binaryWord (Screen.pair n (side v b)) i := by
  rw [binaryWord, Screen.pair_bit]
  exact endSrc_bit v b i.val

theorem edge_src (n : ℕ) (v : Names (Nat.clog 2 n)) (b : Bool)
    (i : Fin (Forest.hashBits n)) :
    ((endSrc (Nat.clog 2 n) b i.val).map (ends v)).getD false =
      hashWord (Forest.edgeInput n (Screen.pair n (side v b))) i := by
  rw [hashWord, Screen.edge_bit]
  exact endSrc_bit v b i.val

end PathPrinting.Physical.LocalBit
