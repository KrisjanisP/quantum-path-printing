module

public import PathPrinting.ArborPulseSpace
public import PathPrinting.ArborPulseIndex
public import PathPrinting.ArborPlug

@[expose] public section
namespace PathPrinting.Forest.Arbor
open Bits.immediate (Cursor blocks blocks_eq)

variable {n a D : ℕ} {X : Type}

/-- The rolling threshold generator emits exactly the walk engine's indexed
blocks, within the cursor/product space and the request's word-step budget. -/
def Order.Pulse : {X : Type} → Order n a X → ℕ → Prop
  | _, .save _ | _, .flip => fun _ => True
  | _, .walk L => fun w => ∀ h : L.Ready,
      (Bits.immediate.trace (L.input h) (L.stages*(L.stages+1))
          (Bits.immediate.start (L.input h) L.stages)).map
          (List.map (Bits.immediate.block (L.input h))) = some (blocks (L.engine h).phases) ∧
      Fintype.card (Cursor L.width L.stages × Fin (2^(2*Bits.width L.width))) ≤
        2^(268*digits n) ∧
      L.stages*(L.stages+1) ≤ 1100*(digits n)^2*w

/-- Word-step fuel for threshold generation only. -/
def Order.wordTicks : {X : Type} → Order n a X → ℕ
  | _, .save _ | _, .flip => 0
  | _, .walk L => L.stages*(L.stages+1)

theorem Order.Sound.pulse (ha : a+22 ≤ digits n) {G : SimpleGraph (Fin n)}
    {o : Order n a X} {μ : PMF X} {w : ℕ}
    (hs : o.Sound G D (Line.positive ha) μ w) : o.Pulse w := by
  cases o with
  | save | flip => trivial
  | walk L =>
    intro h
    refine ⟨blocks_eq (L.input h) L.stages, L.pulse_product_card ha h, ?_⟩
    obtain ⟨_, F, _, _, ht⟩ := (show L.Correct G D μ w _ from hs)
    have hw : w = 2^L.stages - 1 := by rw [ht.price, (L.labels D F).2.2]
    have hb := L.budget ha h
    have hwpos := hb.1
    rw [hb.2.1, Schedule.steps, Comparison.walk_steps, ← hw] at hwpos
    exact (L.pulse_fuel ha h).trans (by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (1100*(digits n)^2) hwpos)

theorem Order.Pulse.wordTicks_le {o : Order n a X} {w : ℕ}
    (hp : o.Pulse w) (hr : o.Ready) : o.wordTicks ≤ 1100*(digits n)^2*w := by
  cases o with
  | save | flip => exact Nat.zero_le _
  | walk L => exact (hp hr).2.2

variable {s t : Fin n} {ha : a+22 ≤ digits n}

/-- The order selected by a valid address, as used in `packet`, has the
rolling generator certificate independently of the supplied oracle. -/
theorem order_pulse (hne : s ≠ t) (i : Index s t ha D) (hi : opOK i) :
    (order (numbered s t (Line.positive ha)) D i).Pulse (debit i) :=
  (order_sound s t (Line.positive ha) D ⊥ hne ha i hi).pulse ha

theorem order_wordTicks (hne : s ≠ t) (i : Index s t ha D) (hi : opOK i) :
    (order (numbered s t (Line.positive ha)) D i).wordTicks ≤ 1100*(digits n)^2*debit i :=
  (order_pulse hne i hi).wordTicks_le (order_sound s t (Line.positive ha) D ⊥ hne ha i hi).ready

end PathPrinting.Forest.Arbor
