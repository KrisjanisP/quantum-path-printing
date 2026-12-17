module

public import PathPrinting.ArborGateFoyer

@[expose] public section
namespace PathPrinting.Physical.LocalBit
open Halo Forest Ingress

variable {N n d p r l : ℕ}

def shellPrice (e : n ≤ 2^Nat.clog 2 N) (f : TagFields N) (p r l : ℕ) :
    {d : ℕ} → Panel n (Nat.clog 2 N) p d → ℕ
  | _, .idle => 0
  | _, .live q b =>
    2*(2*(wingCode p q).length) +
    (pivotCode n f p (Nat.clog 2 N+1+(p+q)) r l (p+q)).length +
    (closeCode (PinPhase.labels e p q b)).length

def shellH {u : ℕ} : {d : ℕ} → Panel n u p d → ℕ
  | _, .idle => 0
  | _, .live q _ => 2*(ribbon p q).length

variable (e : n ≤ 2^Nat.clog 2 N) (f : TagFields N) (J : Panel n (Nat.clog 2 N) p d)

theorem shellPrice_eq (r l : ℕ) : shellPrice e f p r l J = price e f p r l J := by
  cases J with
  | idle => rfl
  | live q b =>
    have h := range_length (p+q) (2^p)
    rw [Circuit.length] at h
    rw [shellPrice,price,wingCode_length,pivot_length,close_length,h]
    ring

theorem shellH_eq : shellH J = rotations J := by
  cases J with
  | idle => rfl
  | live q b => rw [shellH,rotations,ribbon_length]

theorem shell_room (r l : ℕ) (hu : 22 ≤ Nat.clog 2 N) (hd : d ≤ 27*Nat.clog 2 N)
    (hp : p ≤ 27*Nat.clog 2 N) :
    shellPrice e f p r l J ≤ allowance (Nat.clog 2 N) r l ∧
    Fintype.card (Foyer N p (cells J) d r l × Booth d) ≤ 2^(270*Nat.clog 2 N+r*(l+1)) := by
  rw [shellPrice_eq,registers]
  refine ⟨price_le e f J r l hu hd,?_⟩
  apply Halo.card_bank _ _ _ _ _ _ hu hd
  cases J <;> simp only [cells] <;> omega

end PathPrinting.Physical.LocalBit
