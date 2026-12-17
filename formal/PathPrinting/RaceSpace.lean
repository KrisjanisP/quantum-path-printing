module

public import PathPrinting.RaceStore
public import PathPrinting.GrantStore
public import PathPrinting.FrameCodec

@[expose] public section
namespace PathPrinting.Electrical.Race
open Ten Spool

abbrev Panel (n : ℕ) :=
  Fin (5*size n+1) × Fin (128*size n+1) × Fin (size n^6+1) × Fin (size n^200+1) × Coupons n

abbrev Duel (V I : Type) (n : ℕ) := Tag V I × Tag V I × Option (Stub n)

abbrev Shelf (V I : Type) (n d : ℕ) :=
  Spool.Store V I d × Fin (Script.fuel d+2) × Fin (d+1) × Verifier.Bank V n × Panel n × Duel V I n

abbrev Rack (V I : Type) (n d : ℕ) := Fin d → Option (Shelf V I n d)

private theorem race_card_fin_pow (u k : ℕ) (hk : k ≠ 0) :
    Fintype.card (Fin (u^k+1)) ≤ 2^(k*u) := by
  rw [Fintype.card_fin, Nat.mul_comm k u, pow_mul]
  exact Nat.pow_lt_pow_left Nat.lt_two_pow_self hk

theorem panel_card (n : ℕ) : Fintype.card (Panel n) ≤ 2^(1619*size n) := by
  have ha : Fintype.card (Fin (5*size n+1)) ≤ 2^(5*size n) := by
    rw [Fintype.card_fin]
    exact Nat.lt_two_pow_self
  have hb : Fintype.card (Fin (128*size n+1)) ≤ 2^(128*size n) := by
    rw [Fintype.card_fin]
    exact Nat.lt_two_pow_self
  calc
    Fintype.card (Panel n) ≤
        2^(5*size n+(128*size n+(6*size n+(200*size n+1280*size n)))) :=
       card_prod ha (card_prod hb (card_prod (race_card_fin_pow _ 6 (by decide))
         (card_prod (race_card_fin_pow _ 200 (by decide)) (coupons_card n))))
    _ = _ := by congr 1; omega

variable {V I : Type} [Fintype V] [Fintype I] {n d : ℕ}

/-- Reuse the finiteness of a shelf instead of synthesizing the entire
function-space instance in one search. -/
instance rackFintype : Fintype (Rack V I n d) :=
  @Pi.instFintype (Fin d) (fun _ => Option (Shelf V I n d)) _ _
    (fun _ => inferInstanceAs (Fintype (Option (Shelf V I n d))))

theorem duel_card (hv : Fintype.card V ≤ 2^size n)
    (hi : Fintype.card I ≤ 2^size n) (hn : n+1 ≤ 2^size n) :
    Fintype.card (Duel V I n) ≤ 2^(7*size n+6) := by
  have hb : Fintype.card Bool ≤ 2^1 := by decide
  have ht : Fintype.card (Tag V I) ≤ 2^(3*size n+1) := by
    calc
      Fintype.card (Tag V I) ≤ 2^((size n+size n)+(1+size n)) :=
        card_prod (card_prod hv hv) (card_prod hb hi)
      _ = _ := by congr 1; omega
  calc
    Fintype.card (Duel V I n) ≤ 2^((3*size n+1)+((3*size n+1)+((size n+3)+1))) :=
      card_prod ht (card_prod ht (card_option (Stub.card n (size n) hn)))
    _ = _ := by congr 1; omega

theorem shelf_card (hu : 0 < size n) (hv : Fintype.card V ≤ 2^size n)
    (hi : Fintype.card I ≤ 2^size n) (hn : n+1 ≤ 2^size n) :
    Fintype.card (Shelf V I n d) ≤ 2^(1632*size n + d*(6*size n+2)+11) := by
  have hf : Fintype.card (Fin (Script.fuel d+2)) ≤ 2^(2+d) := by
    rw [Fintype.card_fin, Script.fuel_eq, pow_add]
    exact Nat.mul_le_mul_right _ (by decide)
  have hd : Fintype.card (Fin (d+1)) ≤ 2^d := by
    rw [Fintype.card_fin]
    exact Nat.lt_two_pow_self
  calc
    Fintype.card (Shelf V I n d) ≤
        2^((4*size n+d*(6*size n))+((2+d)+(d+((2*size n+3)+(1619*size n+(7*size n+6)))))) :=
      card_prod (Spool.store_card hu hv hi)
        (card_prod hf (card_prod hd (card_prod (Verifier.card_bank n (size n) hv hn)
          (card_prod (panel_card n) (duel_card hv hi hn)))))
    _ = _ := by congr 1; ring

theorem rack_card (hu : 0 < size n) (hv : Fintype.card V ≤ 2^size n)
    (hi : Fintype.card I ≤ 2^size n) (hn : n+1 ≤ 2^size n) :
    Fintype.card (Rack V I n d) ≤ 2^(d*(1632*size n + d*(6*size n+2)+12)) := by
  have hs : Fintype.card (Option (Shelf V I n d)) ≤ 2^(1632*size n + d*(6*size n+2)+12) :=
    card_option (shelf_card hu hv hi hn)
  rw [@Fintype.card_fun (Fin d) (Option (Shelf V I n d)) _ _ _, Fintype.card_fin,
    Nat.mul_comm d, pow_mul]
  exact Nat.pow_le_pow_left hs d

end PathPrinting.Electrical.Race
