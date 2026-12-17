module

public import PathPrinting.PortChoice

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical

def Board.clip (m w : ℕ) : Fin (m+1) := ⟨min w m, by omega⟩

theorem Board.atMost_clip (m L w : ℕ) (a : Fin (m+1)) :
    Board.atMost m L (Board.clip m w).val a.val = Board.atMost m L w a.val := by
  by_cases h : w ≤ m
  · simp [Board.clip, Nat.min_eq_left h]
  · have ha : a.val ≤ m := by omega
    have hw : m ≤ w := by omega
    have ham := Nat.mul_le_mul_right L ha
    have hmw := Nat.mul_le_mul_right L hw
    simp only [Board.clip, Nat.min_eq_right hw, Board.atMost]
    have h₁ : a.val * L ≤ m * L + 10 * m := by omega
    have h₂ : a.val * L ≤ w * L + 10 * m := by omega
    simp [h₁, h₂]

theorem Board.atMost_width (m L : ℕ) (w a : Fin (m+1)) :
    a.val*L ≤ m*(L+10) ∧ w.val*L+10*m ≤ m*(L+10) := by
  have ha : a.val ≤ m := by omega
  have hw : w.val ≤ m := by omega
  have ha' := Nat.mul_le_mul_right L ha
  have hw' := Nat.mul_le_mul_right L hw
  constructor <;> nlinarith

theorem Board.atMost_fin (m L : ℕ) (w a : Fin (m+1)) :
    Board.atMost m L w.val a.val =
      decide ((⟨a.val*L, Nat.lt_succ_of_le (Board.atMost_width m L w a).1⟩ :
        Fin (m*(L+10)+1)) ≤
        ⟨w.val*L+10*m, Nat.lt_succ_of_le (Board.atMost_width m L w a).2⟩) := by
  rfl

namespace Dial
open SimpleGraph Forest Paid

variable {V I : Type} [Fintype V] (C : Dial V) (D : SimpleGraph V)
  (x y : V) (R : Rules) (b : Batch)

theorem portEntry_clip (F : Feed V I) (L w : ℕ) :
    C.portEntry D x y R b F L (Board.clip C.P.shots w).val =
      C.portEntry D x y R b F L w := by
  simp only [portEntry, Board.atMost_clip]

end Dial
end PathPrinting.Electrical
