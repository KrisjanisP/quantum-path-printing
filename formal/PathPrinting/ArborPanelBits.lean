module

public import PathPrinting.ArborPlug
public import PathPrinting.MaskSpace
public import PathPrinting.ArborRuntime

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor
open Physical

set_option synthInstance.maxSize 1024

/-- Simultaneous accounting of the saved writer, countdowns, pending
write, comparison buffers, bus, predicate registers and a fresh tape.
This omits the stack of a dialogue interpreter and code generation. -/
abbrev Named (n a K M : ℕ) :=
  Registers (Fin n) a K M × Scratch (digits n) × InputWord n a ×
    MaskScanSpace (population n) a × Word (pairWidth (population n) a)

def namedWidth (a : ℕ) := streamWidth a + 938 + (accessWidth (a+5)+3) +
  (3*a+133) + tapeWidth (a+5)

variable {n a D r l K M : ℕ} {A : Type} [DecidableEq A] [Fintype A]

private theorem word_card (b : ℕ) : Fintype.card (Word b) = 2^b := by
  simp [Word]

private theorem product_bound {X Y : Type} [Fintype X] [Fintype Y] {i j : ℕ}
    (hx : Fintype.card X ≤ 2^i) (hy : Fintype.card Y ≤ 2^j) :
    Fintype.card (X × Y) ≤ 2^(i+j) := by
  rw [Fintype.card_prod,pow_add]
  exact Nat.mul_le_mul hx hy

theorem named_card (s : Fin n) (ha : a+22 ≤ digits n) (hm : M ≤ 2*(population n)^2)
    (hk : K ≤ population n) : Fintype.card (Named n a K M) ≤ 2^(namedWidth a*digits n) := by
  let p : (⊥ : SimpleGraph (Fin n)).Walk s s := .nil
  have hs := scratch_card (digits n)
  have hw : Fintype.card (InputWord n a) ≤ 2^((accessWidth (a+5)+3)*digits n) :=
    (word_card _).le.trans (Nat.pow_le_pow_right (by decide) (Line.width_le (Fin.pos s) ha))
  have hb : Fintype.card (Word (pairWidth (population n) a)) ≤ 2^(tapeWidth (a+5)*digits n) :=
    (word_card _).le.trans (Nat.pow_le_pow_right (by decide) (pairWidth_le p ha))
  refine (product_bound (registers_card p a K _ ha hk hm) (product_bound hs.le
    (product_bound hw (product_bound (maskScanSpace_le _ _ ha) hb)))).trans ?_
  apply Nat.pow_le_pow_right (by decide)
  unfold namedWidth digits population
  exact le_of_eq (by ring)

omit [DecidableEq A] in
theorem joint_card {I : Type} [Fintype I] (s : Fin n) (ha : a+22 ≤ digits n)
    (hm : M ≤ 2*(population n)^2) (hk : K ≤ population n)
    (hi : Fintype.card (Bool × A × I) ≤ 2^(187*digits n+r*(l+1))) :
    Fintype.card (Named n a K M × Bool × A × I) ≤
      2^((namedWidth a+187)*digits n+r*(l+1)) := by
  rw [Fintype.card_prod]
  refine (Nat.mul_le_mul (named_card s ha hm hk) hi).trans ?_
  rw [← pow_add,Nat.add_mul,Nat.add_assoc]

variable (s t : Fin n) (ha : a+22 ≤ digits n)
  (B : Adapter (Fin n) A (Nat.clog 2 D) r l) (O : A → Word r)
  (m : Scratch (digits n)) (hne : s ≠ t)

theorem packet_room (hD : D ≤ population n) (hA : Fintype.card A ≤ 2^(2*digits n))
    (i : Index s t ha D) :
    (packet s ha B O m t hne i).Room A (187*digits n+r*(l+1)) := by
  rw [packet]
  split
  · exact Order.room s ha B O m hD hA _ _
  · exact (show ∀ {X : Type} (o : Order n a X), o.unused.Room A
        (187*digits n+r*(l+1)) from by intro X o; cases o <;> trivial) _

end PathPrinting.Forest.Arbor
