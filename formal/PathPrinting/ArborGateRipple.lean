module

public import PathPrinting.ArborGateCapture

@[expose] public section
namespace PathPrinting.Physical.LocalBit
open Blocks.Triad

variable {r : ℕ}

abbrev Rail (r : ℕ) := Fin (r+1) ⊕ Unit

def rail (r : ℕ) : Hear r ≃ Bits (Rail r) := join (Equiv.refl _) single

def binaryWord (x : Fin (2^r)) : Bits (Fin r) := fun i => x.val.testBit i.val

def ripple : Ripple.Gate r → Gate (Fin r) (Rail r)
  | .step i f =>
    Gate.binary (.inl i.succ) (.input i) (.work (.inl i.castSucc)) f
      (by simp) (by
        intro he
        have h := congrArg Fin.val (Sum.inl.inj (Source.work.inj he))
        simp at h)
  | .copy =>
    Gate.unary (.inr ()) (.work (.inl (Fin.last r))) id (by simp)

theorem ripple_act (x : Fin (2^r)) (g : Ripple.Gate r) (z : Hear r) :
    (ripple g).act (binaryWord x) (rail r z) = rail r (listen x g z) := by
  obtain ⟨s,b⟩ := z
  cases g with
  | step i f =>
    rw [ripple,Gate.binary_act]
    funext j
    rcases j with k | ⟨⟩
    · by_cases h : k = i.succ
      · subst k
        simp [rail,join,glue,Source.get,binaryWord,Blocks.Triad.listen,Ripple.Gate.act]
      · simp [rail,join,glue,h,Blocks.Triad.listen,Ripple.Gate.act]
    · rw [Function.update_of_ne (by simp)]; rfl
  | copy =>
    rw [ripple,Gate.unary_act]
    funext j
    rcases j with k | ⟨⟩
    · rw [Function.update_of_ne (by simp)]; rfl
    · rw [Function.update_self]; rfl

def extra (r : ℕ) (i : Fin (r+1)) : Option (Fin r) :=
  if h : i.val < r then some ⟨i.val,h⟩ else none

def widen (x : Fin (2^r)) : Fin (2^(r+1)) := Fin.castLE (by rw [pow_succ]; omega) x

theorem extra_bits (x : Fin (2^r)) (i : Fin (r+1)) :
    ((extra r i).map (binaryWord x)).getD false = binaryWord (widen x) i := by
  unfold extra
  split
  · rfl
  · rename_i h
    exact (Nat.testBit_lt_two_pow
      (x.isLt.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt h)))).symm

def wide (g : Ripple.Gate (r+1)) : Gate (Fin r) (Rail (r+1)) :=
  (ripple g).mount (feed _ (extra r))

theorem wide_act (x : Fin (2^r)) (g : Ripple.Gate (r+1)) (z : Hear (r+1)) :
    (wide g).act (binaryWord x) (rail _ z) = rail _ (listen (widen x) g z) := by
  have h := (feed_fits (J := Rail (r+1)) _ _ _ (extra_bits x)).act (ripple g) (rail _ z)
  exact h.trans (ripple_act _ _ _)

def rangeCircuit (r k : ℕ) : Circuit (Halo.below r k) binaryWord (rail (r+1)) where
  gate := wide
  flag := ⟨fun _ => .work (.inr ()),fun z => z 0⟩
  acts := wide_act
  reads _ _ := rfl

def zeroCircuit (r : ℕ) : Circuit (Halo.empty r) binaryWord (rail r) where
  gate := ripple
  flag := ⟨fun _ => .work (.inr ()),fun z => !z 0⟩
  acts := ripple_act
  reads _ _ := rfl

theorem range_length (r k : ℕ) : (rangeCircuit r k).code.length = 4*r+7 := by
  rw [Circuit.length,Halo.Test.cost_eq]
  simp only [Halo.below,Ripple.program_length]
  omega

theorem zero_length (r : ℕ) : (zeroCircuit r).code.length = 4*r+3 := by
  rw [Circuit.length,Halo.Test.cost_eq]
  simp only [Halo.empty,Ripple.program_length]
  omega

end PathPrinting.Physical.LocalBit
