module

public import PathPrinting.ArborShifts
public import PathPrinting.ArborPulseBook

@[expose] public section
namespace PathPrinting.Forest.Arbor

/-- Upper tariff in actual one-bit writes for arithmetic, including resets.
The seven-word driver writes are already counted in the physical front. -/
def pencil (u : ℕ) := 2200000*u^3

theorem pencil_bound {u b : ℕ} (hu : 1 ≤ u) (hw : Bits.width b ≤ 67*u) :
    6*Bits.width b + Bits.roundDepth b*6*Bits.width b ≤ pencil u := by
  have hr : Bits.roundDepth b ≤ (73*u)^2 := Nat.pow_le_pow_left (by omega) _
  calc
    _ ≤ 6*(67*u) + (73*u)^2*6*(67*u) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hw) (Nat.mul_le_mul (Nat.mul_le_mul_right _ hr) hw)
    _ = 402*u + 2142258*u^3 := by ring
    _ ≤ 402*u^3 + 2142258*u^3 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) u)) _
    _ ≤ pencil u := by unfold pencil; omega

private theorem position_bound {u : ℕ} (hu : 22 ≤ u) : pencil u + 1 ≤ 2^(4*u) := by
  have hn : 1 ≤ u^3 := Nat.one_le_pow _ _ (by omega)
  have h1 : 2200001 ≤ 2^u := le_trans (by decide : 2200001 ≤ 2^22)
    (Nat.pow_le_pow_right (by decide) hu)
  calc
    pencil u + 1 ≤ 2200001*u^3 := by unfold pencil; omega
    _ ≤ 2^u*(2^u)^3 := Nat.mul_le_mul h1 (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 3)
    _ = _ := by rw [← pow_mul,← pow_add]; congr 1; omega

variable {n a D : ℕ} {X : Type}

namespace Line
variable (L : Line n a X)

/-- Arithmetic deck and parity, descending stage and square counters,
choice of one of four blocks, and next bit-write position. -/
abbrev File := Bits.Deck 6 (Bits.width L.width) × Fin (L.stages+1) × Fin (L.stages+1) ×
    Fin 4 × Fin (pencil (digits n)+1)

theorem file_card (ha : a+22 ≤ digits n) (h : L.Ready) :
    Fintype.card L.File ≤ 2^(880*digits n) := by
  have hk : L.stages ≤ 32*digits n :=
    (stage_bits (by omega : 20 ≤ digits n) h.clock h.prec).1
  have hw := L.fits ha h
  have hk' : L.stages+1 ≤ 2^(33*digits n) := le_trans (by omega : L.stages+1 ≤ 33*digits n)
    Nat.lt_two_pow_self.le
  have hd : Fintype.card (Bits.Deck 6 (Bits.width L.width)) ≤ 2^(1+2*(6*Bits.width L.width)) := by
    unfold Bits.Deck
    rw [Fintype.card_prod,Fintype.card_bool,Bits.duo_card,pow_add,pow_one]
  unfold File
  rw [Fintype.card_prod,Fintype.card_prod _ (Fin (L.stages+1) × _),
    Fintype.card_prod _ (Fin 4 × _),Fintype.card_prod (Fin 4)]
  simp only [Fintype.card_fin]
  refine (Nat.mul_le_mul hd (Nat.mul_le_mul hk' (Nat.mul_le_mul hk'
    (Nat.mul_le_mul (by decide : 4 ≤ 2^2) (position_bound (by omega : 22 ≤ digits n)))))).trans ?_
  simp only [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end Line

open Bits.immediate (Engine blocks)

def Order.Arithmetic (e : ∀ b, Engine b) : {X : Type} → Order n a X → Prop
  | _, .save _ | _, .flip => True
  | _, .walk L => ∀ h : L.Ready,
      Fintype.card L.File ≤ 2^(880*digits n) ∧
      ∀ d : Bits.Deck 6 (Bits.width L.width),
        let run := (e L.width).observe (L.input h) L.stages d
        run.2.1 = blocks (L.engine h).phases ∧
          run.2.2 ≤ pencil (digits n) * (L.stages*(L.stages+1))

theorem Order.arithmetic (ha : a+22 ≤ digits n) (e : ∀ b, Engine b) (o : Order n a X) :
    o.Arithmetic e := by
  cases o with
  | save | flip => trivial
  | walk L =>
    intro h
    refine ⟨L.file_card ha h,fun d => ⟨(e L.width).observe_trace _ _ _,?_⟩⟩
    exact ((e L.width).observe_cost_le (L.input h) L.stages d).trans
      ((Nat.mul_le_mul_left _ (pencil_bound (by omega) (L.fits ha h))).trans_eq (Nat.mul_comm _ _))

/-- One family indexed only by precision. It works for all public
addresses and arbitrary initial deck contents, before any oracle. -/
theorem arithmetic (s t : Fin n) (ha : a+22 ≤ digits n) (D : ℕ) :
    ∃ e : ∀ b, Engine b, ∀ i : Index s t ha D,
      (order (numbered s t (Line.positive ha)) D i).Arithmetic e :=
  ⟨fun b => Classical.choice (Bits.immediate.engine b),fun _ => Order.arithmetic ha _ _⟩

end PathPrinting.Forest.Arbor
