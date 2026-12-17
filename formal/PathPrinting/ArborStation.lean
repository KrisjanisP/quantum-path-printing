module

public import PathPrinting.ArborStock
public import PathPrinting.ArborResume

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor
open Dialogue

set_option synthInstance.maxSize 1024

def stationWidth (a : ℕ) := deskWidth (a+2)+3 + 400 + turnWidth a

variable {V : Type} [Fintype V] {a : ℕ} (b : Setup V) (c : V → ℕ)

abbrev Balance (V : Type) [Fintype V] := Fin (2^(400*Nat.clog 2 (Fintype.card V)))

def codes (V : Type) [Fintype V] (a : ℕ) := 2^(stationWidth a * Nat.clog 2 (Fintype.card V))

/-- A fixed controller for all graph inputs, desk states and balances.
`unroll` observes a run; the only evolving code is the state returned
by `step` after each reply. No claim about evaluating that function. -/
structure Station (b : Setup V) (c : V → ℕ) (a : ℕ) where
  State : Type
  [finite : Fintype State]
  room : Fintype.card State ≤ codes V a
  step : State → Dialogue.Instruction (panel b c (a+2)) (Turn V a) State
  enter : StreamState V a → Balance V → State
  exact_turn : ∀ fallback x m,
    Dialogue.Instruction.unroll step fallback (codes V a) (enter x m) = schedule b c a x m.val

attribute [instance] Station.finite

/-- Every suspended micro-request fits, including replies of probability
zero and a reservation that exhausts the last unit of the deadline. -/
theorem station (ha : a+22 ≤ Nat.clog 2 (Fintype.card V)) :
    Nonempty (Station b c a) := by
  let l := Nat.clog 2 (Fintype.card V)
  let I := StreamState V a × Balance V
  let t := fun z : I => schedule b c a z.1 z.2.val
  have ht (z : I) : Seats (t z) (2^(turnWidth a*l)) :=
    schedule_packed b c ha z.1 z.2.val z.2.isLt
  obtain ⟨U,hU,h⟩ := pool_family ht
  have hm : U.card ≤ codes V a := by
    have hs := state_card (.nil : (⊥ : SimpleGraph V).Walk b.s b.s) a ha
    apply hU.trans
    rw [show Fintype.card I = Fintype.card (StreamState V a) * 2^(400*l) by
      simp only [I,Balance,Fintype.card_prod,Fintype.card_fin,l]]
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hs)).trans ?_
    simp only [codes,stationWidth,Nat.add_mul,pow_add,l]
    exact le_rfl
  obtain ⟨S,inst,room,step,start,he⟩ :=
    fitsPool_family_machine hm h (replies_full _ _ _)
  exact ⟨{ State := S, finite := inst, room := room, step := step,
           enter := fun x m => start (x,m), exact_turn := fun f x m => he f (x,m) }⟩

variable {b c}

theorem Station.encoding (C : Station b c a) :
    Nonempty (C.State ↪ (Fin (stationWidth a * Nat.clog 2 (Fintype.card V)) → Bool)) := by
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  exact C.room

end PathPrinting.Forest.Arbor
