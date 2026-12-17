module

public import PathPrinting.ArborMicroVote
public import PathPrinting.ArborCountPlug

@[expose] public section
namespace PathPrinting.Forest.Arbor
open Dialogue

variable {V S : Type} [Fintype V] {a : ℕ} {b : Setup V} {c : V → ℕ}

/-- Instructions for a complete turn before the hard deadline is applied.
`x` is the frozen desk at entry and `S` is the changing token. -/
abbrev TurnCode (b : Setup V) (c : V → ℕ) (a : ℕ) (S : Type) :=
  StreamState V a → ConsoleStep b c (a+2) (Tick V (StreamState V a)) S

abbrev DirectState (V : Type) [Fintype V] (a : ℕ) (S : Type) :=
  StreamState V a × Option (Balance V × S)

variable (p : TurnCode b c a S)

def TurnCode.initial (x : StreamState V a) (m : Balance V) : DirectState V a S :=
  (x,some (m,(p x).start))

/-- The initial balance is read only at entry. The current balance lives
in the clipped token, so every desk and deadline share one transition. -/
def TurnCode.next (z : DirectState V a S) :
    Dialogue.Instruction (runPanel b c (a+2)) (Turn V a) (DirectState V a S) :=
  (((p z.1).clip 0).step z.2).recode (fun y => (z.1,y))

def TurnCode.Correct : Prop :=
  ∀ x, (p x).Realizes ((program b a x).replaceCalls (countLower b c))

variable {p}

theorem TurnCode.Correct.tracks (v : p.Correct) (x : StreamState V a) (m : Balance V) :
    Tracks p.next (p.initial x m) (countSchedule b c a x m.val) :=
  Tracks.recode ((v x).clip m) (fun y => (x,y)) (fun _ => rfl)

theorem TurnCode.Correct.unroll (v : p.Correct) (ha : a+22 ≤ Nat.clog 2 (Fintype.card V))
    (fallback) (x : StreamState V a) (m : Balance V) :
    Dialogue.Instruction.unroll p.next fallback (codes V a) (p.initial x m) =
      schedule b c a x m.val := by
  have h := v.tracks x m
  rw [countSchedule_eq] at h
  have ht := schedule_packed b c ha x m.val m.isLt
  apply h.unroll (replies_full _ _ _)
  apply Dialogue.FitsSize.mono ht
  exact Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right _ (show turnWidth a ≤ stationWidth a by unfold stationWidth; omega))

section
noncomputable section
set_option synthInstance.maxSize 1024
variable [Fintype S]

theorem direct_room (b : Setup V) (ha : a+22 ≤ Nat.clog 2 (Fintype.card V))
    (hs : Fintype.card S ≤ 2^(driverWidth a * Nat.clog 2 (Fintype.card V))) :
    Fintype.card (DirectState V a S) ≤ codes V a := by
  let l := Nat.clog 2 (Fintype.card V)
  have hl : 1 ≤ l := by dsimp [l]; omega
  have hd := state_card (.nil : (⊥ : SimpleGraph V).Walk b.s b.s) a ha
  have ht : 2^(400*l) * Fintype.card S + 1 ≤ 2^(turnWidth a*l) := by
    have he := Nat.mul_le_mul_left (2^(400*l)) hs
    change 2^(400*l) * _ ≤ 2^(400*l) * 2^(driverWidth a*l) at he
    rw [← pow_add] at he
    exact he.trans_lt (Nat.pow_lt_pow_right (by decide)
      (by unfold turnWidth; simp only [Nat.add_mul,one_mul]; omega))
  rw [Fintype.card_prod,Stepper.clip_state_card]
  refine (Nat.mul_le_mul hd ht).trans ?_
  rw [← pow_add]
  unfold codes stationWidth
  exact Nat.pow_le_pow_right (by decide)
    (by simp only [Nat.add_mul,l]; omega)

/-- The finite instance and the proof of observation fuel are used only
by the verification interface. `next` and `initial` are the running code. -/
def TurnCode.station (p : TurnCode b c a S) (v : p.Correct)
    (ha : a+22 ≤ Nat.clog 2 (Fintype.card V))
    (hs : Fintype.card S ≤ 2^(driverWidth a * Nat.clog 2 (Fintype.card V))) :
    Station b c a where
  State := DirectState V a S
  room := direct_room b ha hs
  step := p.next
  enter := p.initial
  exact_turn := v.unroll ha

end
end
end PathPrinting.Forest.Arbor
