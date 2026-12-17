module

import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Tactic.Ring

@[expose] public section

namespace PathPrinting.Electrical.Beam

theorem charge_poly (F l N u : ℕ) (hn : 1 ≤ N) (hu : u ≤ N) :
    let S := (13+2*(F*N+1))*(830*N+1)
    let E := S + (3*(830*N+1)+18)*S
    let X := (10^10*(30*N)^5+8500*(30*N)^2) + 3*(2*((16*u+12)*(F*N)+2))
    S+E + (4*E+(18*(l+1)+4)) + X ≤ 10^19*(1+F)*(l+1)*N^5 := by
  intro S E X
  let C := (1+F)*N^5
  let s := 15*831
  let e := 2512*s
  have hF : 1 ≤ 1+F := by omega
  have hl : 1 ≤ l+1 := by omega
  have hp (k : ℕ) (hk : k ≤ 5) : N^k ≤ N^5 := Nat.pow_le_pow_right hn hk
  have hC : 1 ≤ C := Nat.mul_le_mul hF (by simpa only [pow_zero] using hp 0 (by omega))
  have hNC : N^5 ≤ C := by simpa only [one_mul] using Nat.mul_le_mul_right (N^5) hF
  have hS : S ≤ s*((1+F)*N^2) := by
    have h₁ : 13+2*(F*N+1) ≤ 15*((1+F)*N) := by
      calc
        _ = 15 + 2*(F*N) := by ring
        _ ≤ 15*N + 2*(F*N) := Nat.add_le_add_right (Nat.mul_le_mul_left 15 hn) _
        _ ≤ 15*N + 15*(F*N) := Nat.add_le_add_left (Nat.mul_le_mul_right (F*N) (by omega)) _
        _ = _ := by ring
    have h₂ : 830*N+1 ≤ 831*N := by omega
    calc
      S ≤ (15*((1+F)*N))*(831*N) := Nat.mul_le_mul h₁ h₂
      _ = _ := by dsimp only [s]; ring
  have hE : E ≤ e*((1+F)*N^3) := by
    have h₁ : 1+(3*(830*N+1)+18) ≤ 2512*N := by omega
    calc
      E = (1+(3*(830*N+1)+18))*S := by dsimp only [E]; ring
      _ ≤ (2512*N)*(s*((1+F)*N^2)) := Nat.mul_le_mul h₁ hS
      _ = _ := by dsimp only [e]; ring
  have hSC : S ≤ s*C := hS.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hp 2 (by omega))))
  have hEC : E ≤ e*C := hE.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hp 3 (by omega))))
  have hX : X ≤ 10^18*C := by
    have hU : 16*u+12 ≤ 28*N := by omega
    have hFN : F*N^2 ≤ C := Nat.mul_le_mul (by omega) (hp 2 (by omega))
    have hPrice : (16*u+12)*(F*N) ≤ 28*C := by
      calc
        _ ≤ (28*N)*(F*N) := Nat.mul_le_mul_right _ hU
        _ = 28*(F*N^2) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hFN
    calc
      X = (10^10*30^5)*N^5+(8500*30^2)*N^2+6*((16*u+12)*(F*N)+2) := by
        dsimp only [X]
        ring
      _ ≤ (10^10*30^5)*C+(8500*30^2)*C+6*(28*C+2*C) :=
        Nat.add_le_add
          (Nat.add_le_add (Nat.mul_le_mul_left _ hNC)
            (Nat.mul_le_mul_left _ ((hp 2 (by omega)).trans hNC)))
          (Nat.mul_le_mul_left _ (Nat.add_le_add hPrice (Nat.mul_le_mul_left 2 hC)))
      _ = (10^10*30^5+8500*30^2+6*(28+2))*C := by ring
      _ ≤ _ := Nat.mul_le_mul_right C (by norm_num)
  let K := s+5*e+10^18
  have hBase : S+5*E+X ≤ K*C := by
    calc
      _ ≤ s*C+5*(e*C)+10^18*C :=
        Nat.add_le_add (Nat.add_le_add hSC (Nat.mul_le_mul_left 5 hEC)) hX
      _ = _ := by dsimp only [K]; ring
  have hCB : C ≤ C*(l+1) := by simpa only [mul_one] using Nat.mul_le_mul_left C hl
  have hBC : l+1 ≤ C*(l+1) := by simpa only [one_mul] using Nat.mul_le_mul_right (l+1) hC
  calc
    _ = S+5*E+X+(18*(l+1)+4) := by ring
    _ ≤ K*(C*(l+1))+22*(C*(l+1)) :=
      Nat.add_le_add (hBase.trans (Nat.mul_le_mul_left K hCB))
        ((show 18*(l+1)+4 ≤ 22*(l+1) by omega).trans (Nat.mul_le_mul_left 22 hBC))
    _ = (K+22)*(C*(l+1)) := by ring
    _ ≤ 10^19*(C*(l+1)) := Nat.mul_le_mul_right _ (by norm_num [K, e, s])
    _ = _ := by dsimp only [C]; ring

end PathPrinting.Electrical.Beam
