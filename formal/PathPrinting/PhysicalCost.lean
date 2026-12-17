module

public import PathPrinting.PhysicalControl
public import PathPrinting.WireBudget

@[expose] public section
noncomputable section
namespace PathPrinting.Physical
open Comparison
variable {V X : Type} {d j u : ℕ}

def Head.rotations : Head V j d → ℕ
  | .idle => 0
  | @live _ _ _ q _ _ _ _ => 2*((wires j).length + (wires (j+q)).length)

theorem Head.active_le (H : Head V j d) : H.active ≤ 1 := by cases H <;> simp [Head.active]

/-- Prices are separate so a query count never has to treat a
register-wide permutation as a one-bit gate. -/
structure Tariff where
  basic : ℕ
  query : ℕ
  localOp : ℕ

def Tariff.raw : Tariff := ⟨0,1,0⟩

/-- Basic allowance: loader, enable, scheduled wires and writes,
one selection tap per toggle, and branch-controlled Hadamards.
Local allowance: two address permutations per oracle, result copies,
word exchange, mask and its inverse, zero swap with phase, pin phase,
flag and endpoint decoding. The last batch is reserved on every live read. -/
def Deck.charge (D : Deck V X j) (Q : Tariff) (l : ℕ) (b : Ripple.Bill) :=
  let a := D.face.active
  Q.basic * (D.rig.boot.price + 1 + b.extra + b.toggles + b.turns*D.face.rotations) +
  Q.query * (b.turns * (a*(4*(l+1))) + a*(2*(l+1))) +
  Q.localOp * (b.turns * (a*(8*(l+1)+3)+4) + (a*(4*(l+1)+1)+2))

def Tariff.rate (Q : Tariff) (u l : ℕ) :=
  Q.basic * (2*Forest.wireRate u + 136*u) + Q.query * (6*(l+1)) +
    Q.localOp * (12*(l+1)+10)

theorem Tariff.raw_rate (u l : ℕ) : raw.rate u l = 6*(l+1) := by
  simp [raw,rate]

theorem Deck.charge_le (D : Deck V X j) (Q : Tariff) (l : ℕ) (b : Ripple.Bill)
    (hu : 20 ≤ u) (hd : D.rig.width ≤ 27*u) (hr : D.face.rotations ≤ 108*u)
    (he : b.extra ≤ Forest.wireRate u) (hw : 1 ≤ b.turns) :
    D.charge Q l b ≤ Q.rate u l * b.turns := by
  have hl : D.rig.boot.price + 1 + b.extra + b.toggles ≤ 2*Forest.wireRate u + 28*u := by
    have ht : b.toggles ≤ b.extra := by unfold Ripple.Bill.extra; omega
    have hp := D.rig.boot.bound
    omega
  have ha (n : ℕ) : D.face.active * n ≤ n := by
    simpa using Nat.mul_le_mul_right n D.face.active_le
  have hi {x y : ℕ} (h : x ≤ y) : x ≤ y * b.turns :=
    h.trans (Nat.le_mul_of_pos_right _ hw)
  have hj {x y : ℕ} (h : x ≤ y) : b.turns * x ≤ y * b.turns :=
    (Nat.mul_comm _ _).le.trans (Nat.mul_le_mul_right _ h)
  unfold Deck.charge Tariff.rate
  simp only [Nat.add_mul, Nat.mul_assoc]
  refine Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ ?_)
    (Nat.mul_le_mul_left _ ?_)) (Nat.mul_le_mul_left _ ?_)
  · have := Nat.add_le_add (hi hl) (hj hr)
    simp only [Nat.add_mul,Nat.mul_assoc] at this
    omega
  · have := Nat.add_le_add (hj (ha (4*(l+1)))) (hi (ha (2*(l+1))))
    simp only [Nat.add_mul,Nat.mul_assoc,one_mul] at this
    omega
  · have := Nat.add_le_add (hj (Nat.add_le_add_right (ha (8*(l+1)+3)) 4))
      (hi (Nat.add_le_add_right (ha (4*(l+1)+1)) 2))
    simp only [Nat.add_mul,Nat.mul_assoc,one_mul] at this
    omega

end PathPrinting.Physical
