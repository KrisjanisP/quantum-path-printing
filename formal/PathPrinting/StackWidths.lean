module

public import PathPrinting.Depth
public import PathPrinting.TagBits

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

open Direction SimpleGraph

def frameWidth (n : ℕ) := 19*baseLog n+1

variable {V : Type} [Fintype V] {G : SimpleGraph V} {s t : V}

theorem stack_widths (p : G.Walk s t) (hp : p.IsPath) (T a : ℕ)
    (hu : T ≤ 8*p.length) (hn : a+17 ≤ Nat.clog 2 (Fintype.card V)) :
    let n := Fintype.card V
    let Q := scheme p T a
    let L := SeedWalk.trials (confidence n a)
    1 + Q.L*Q.N^16 < 2^frameWidth n ∧
      ∀ M ≤ 2*n^2, (frameWidth n+1+metaBits (width n) L+45)*(Q.m+1)+
        2*M.size ≤ 612*Nat.clog 2 n := by
  let n := Fintype.card V
  let Q := scheme p T a
  let j := baseLog n
  let ℓ := Nat.clog 2 n
  change a+17 ≤ ℓ at hn
  obtain ⟨hd, _, hL, hN⟩ := scheme_depth p hp T a hu hn
  have hj : 0 < j := (baseLog_spec n (by omega)).1
  have hmeta := meta_bound n a hn
  have hNdef : Q.N = 2^j := rfl
  constructor
  · have hprod : Q.L * Q.N^16 ≤ Q.N^18 := by
      calc
        _ ≤ Q.N^2 * Q.N^16 := Nat.mul_le_mul_right _ hL
        _ = Q.N^18 := by rw [← pow_add]
    have hpos : 0 < Q.N^18 := by positivity
    have hpow : 2^frameWidth n = 2 * Q.N^19 := by
      rw [frameWidth, hNdef, ← pow_mul, Nat.mul_comm j 19, pow_add]
      simp [j, Nat.mul_comm]
    rw [hpow, pow_succ]
    nlinarith
  · intro M hM
    have hframe : frameWidth n+1+metaBits (width n)
        (SeedWalk.trials (confidence n a))+45 ≤ 101*j := by
      change 19*j+1+1+_+45 ≤ 101*j
      omega
    have hmul := Nat.mul_le_mul_right (Q.m+1) hframe
    have hnsize : n ≤ 2^ℓ := Nat.le_pow_clog (by decide) n
    have hbound : M ≤ 2^(1+2*ℓ) := by
      calc
        M ≤ 2*n^2 := hM
        _ ≤ 2*(2^ℓ)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hnsize 2)
        _ = 2^(1+2*ℓ) := by rw [Nat.mul_comm 2 ℓ, pow_add, pow_mul]; ring
    have hsize : M.size ≤ 2+2*ℓ := by
      apply Nat.size_le.mpr
      have hpos : 0 < 2^(1+2*ℓ) := by positivity
      have he : 2+2*ℓ = (1+2*ℓ)+1 := by omega
      rw [he, pow_succ]
      omega
    change (frameWidth n+1+metaBits (width n)
      (SeedWalk.trials (confidence n a))+45)*(Q.m+1)+2*M.size ≤ 612*ℓ
    nlinarith

end PathPrinting.Forest
