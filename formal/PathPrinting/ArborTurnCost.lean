module

public import PathPrinting.ArborTurnstile
public import PathPrinting.ArborRefit

@[expose] public section
namespace PathPrinting.Physical.Ingress

variable {n u p r l k : ℕ} {A T Z G R : Type}
  {h : n ≤ 2^u} {B : Adapter (Fin n) A p r l}
  {P : Selector.Pinout u B} {C : Chip h B T Z}
  (L : Leads P C) (F : Guard u G R) (s : Fin n) (q : ℕ)
local notation "size" => u+1+(p+q)
local notation "enc" => bus (indexLabel h) p q
local notation "a₀" => B.first (s,0)

def factor (u p l k : ℕ) := 2*(210*u+Chip.delay u p l+k)+27*u+1

theorem Leads.fetch_size :
    (L.fetch F s q).count = 2*(l+1) ∧
      (L.fetch F s q).length = 2*((l+1)*(1+2*(Selector.program u p n).length)) +
        2*((code u p q n).length+C.code.length+F.gates.length) + size := by
  obtain ⟨hlc,hll⟩ := (L.bindWires q R).load_size (d := size) n (P.address a₀)
  simp only [Leads.fetch,Leads.prepare,Leads.accessing,Leads.analyze,parseSteps,
    Script.count_append,Script.count_inverse,Script.length_inverse,List.length_append,
    Script.stow_count,Script.stow_length,hlc,hll,(actions_size _ _ _ _).1,
    (actions_size _ _ _ _).2,(stamp_size _ _ _ _).1,(stamp_size _ _ _ _).2]
  constructor <;> omega

theorem Leads.fetch_expands (keep : Fin n → Fin n → Bool) [Fintype Z]
    (hc : C.Fits) (hd : size ≤ 27*u) (hk : F.gates.length ≤ k) :
    Script.Expands (factor u p l k) (P.fetch enc s keep a₀) (L.fetch F s q) := by
  let U := (l+1)*(1+2*(Selector.program u p n).length)
  let M := factor u p l k
  have ho : (P.fetch enc s keep a₀).count = 2*(l+1) ∧
      (P.fetch enc s keep a₀).length = 2*U+1 := by
    obtain ⟨hlc,hll⟩ := (P.feed enc s).load_size (d := size) n (P.address a₀)
    simp only [Selector.Pinout.fetch,Selector.Wiring.execute,Script.count_append,
      Script.count_inverse,Script.length_inverse,List.length_append,Script.free,
      Script.count,List.length_cons,List.length_nil,hlc,hll]
    dsimp only [U]
    constructor <;> omega
  have hU : 2*(l+1) ≤ 2*U := by
    apply Nat.mul_le_mul_left
    dsimp only [U]
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (l+1)
      (show 1 ≤ 1+2*(Selector.program u p n).length by omega)
  have hp : (code u p q n).length ≤ 210*u := by
    have := code_length u p q n
    omega
  have hlocal : 2*((code u p q n).length+C.code.length+F.gates.length) + size ≤ M := by
    have := hc.gates
    dsimp only [M,factor]
    omega
  have hM : 1 ≤ M := by
    dsimp only [M,factor]
    omega
  have hgap := Nat.mul_le_mul_right (2*U-2*(l+1)) hM
  rw [Nat.one_mul,Nat.mul_sub] at hgap
  have hscaled := Nat.mul_le_mul_left M hU
  obtain ⟨hcnt,hlen⟩ := L.fetch_size F s q
  change (L.fetch F s q).length =
    2*U + 2*((code u p q n).length+C.code.length+F.gates.length) + size at hlen
  rw [Script.Expands,ho.1,ho.2,hcnt,hlen]
  refine ⟨rfl,?_⟩
  change 2*U + 2*((code u p q n).length+C.code.length+F.gates.length) + size +
    M*(2*(l+1)) ≤ 2*(l+1) + M*(2*U+1)
  rw [Nat.mul_add M (2*U) 1,Nat.mul_one]
  omega

end PathPrinting.Physical.Ingress
