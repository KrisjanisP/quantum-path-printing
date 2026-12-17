module

public import PathPrinting.TablePack

@[expose] public section
noncomputable section
namespace PathPrinting.Balls.Table

def entryWidth (R m u : ℕ) := u+u+(R+m+(R*(u+1)+u+1))
def panelWidth (A R m u : ℕ) := A*A*(entryWidth R m u + 1)
def savedWidth (A R m u : ℕ) :=
  (A*(u+1)+(A*(u+1)+A*(u+1)))+(m+panelWidth A R m u+1)
def width (A R m u : ℕ) :=
  (m+(A*(u+1)+A*(u+1))+panelWidth A R m u+1)+m*(savedWidth A R m u+1)

private theorem card_prod {X Y : Type} [Fintype X] [Fintype Y] {a b : ℕ}
    (hx : Fintype.card X ≤ 2^a) (hy : Fintype.card Y ≤ 2^b) :
    Fintype.card (X × Y) ≤ 2^(a+b) := by
  rw [Fintype.card_prod, pow_add]
  exact Nat.mul_le_mul hx hy

private theorem card_sum {X Y : Type} [Fintype X] [Fintype Y] {a b : ℕ}
    (hx : Fintype.card X ≤ 2^a) (hy : Fintype.card Y ≤ 2^b) :
    Fintype.card (X ⊕ Y) ≤ 2^(a+b+1) := by
  rw [Fintype.card_sum, pow_add, pow_add]
  have ha : 1 ≤ 2^a := Nat.one_le_pow _ _ (by decide)
  have hb : 1 ≤ 2^b := Nat.one_le_pow _ _ (by decide)
  simp only [pow_one]
  nlinarith

private theorem card_slots {X : Type} [Fintype X] {a : ℕ}
    (hx : Fintype.card X ≤ 2^a) (k : ℕ) :
    Fintype.card (Slots X k) ≤ 2^(k*(a+1)) := by
  have ho : Fintype.card (Option X) ≤ 2^(a+1) := by
    rw [Fintype.card_option, pow_add]
    simp only [pow_one]
    have h : 1 ≤ 2^a := Nat.one_le_pow _ _ (by decide)
    omega
  rw [Nat.mul_comm k (a+1), pow_mul]
  simpa [Slots, Fintype.card_fun] using Nat.pow_le_pow_left ho k

private theorem card_fin (m : ℕ) : Fintype.card (Fin (m+1)) ≤ 2^m := by
  simpa using (Nat.lt_two_pow_self (n := m))

private theorem card_counter (R m : ℕ) :
    Fintype.card (Fin (R*2^m+1)) ≤ 2^(R+m) := by
  simp only [Fintype.card_fin, pow_add]
  have h := Nat.lt_two_pow_self (n := R)
  have hm : 1 ≤ 2^m := Nat.one_le_pow _ _ (by decide)
  nlinarith

set_option synthInstance.maxSize 2048 in
theorem register_card {V : Type} [Fintype V] {u : ℕ}
    (hv : Fintype.card V ≤ 2^u) (A R m : ℕ) :
    Fintype.card (Register V A R m) ≤ 2^width A R m u := by
  have he : Fintype.card (Entry V R m) ≤ 2^entryWidth R m u := by
    simpa [Entry, entryWidth] using
      card_prod (card_prod hv hv)
        (card_prod (card_counter R m) (card_sum (card_slots hv R) hv))
  have hp : Fintype.card (Panel V A R m) ≤ 2^panelWidth A R m u := by
    simpa [Panel, panelWidth] using card_slots he (A*A)
  have hs : Fintype.card (Saved V A R m) ≤ 2^savedWidth A R m u := by
    simpa [Saved, savedWidth] using
      card_prod (card_prod (card_slots hv A) (card_prod (card_slots hv A) (card_slots hv A)))
        (card_sum (card_fin m) hp)
  simpa [Register, width] using
    card_prod (card_sum (card_prod (card_fin m) (card_prod (card_slots hv A) (card_slots hv A))) hp)
      (card_slots hs m)

end PathPrinting.Balls.Table
