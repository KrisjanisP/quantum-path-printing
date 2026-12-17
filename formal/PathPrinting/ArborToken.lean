module

public import PathPrinting.ArborStepper
public import PathPrinting.ArborStation

@[expose] public section
namespace PathPrinting.Dialogue.Stepper
open Forest Arbor

variable {V A S : Type} [Fintype V] {a : ℕ} {b : Setup V} {c : V → ℕ}

/-- Carry the unspent balance across replies. An unaffordable ask spends
only that balance, then enters the state that returns `none`. -/
def clip (p : Stepper (panel b c a) A S) (m : Balance V) :
    Stepper (panel b c a) (Option A) (Option (Balance V × S)) :=
  ⟨some (m,p.start), fun
    | none => .halt none
    | some (r,s) => match p.step s with
      | .halt x => .halt (some x)
      | .ask i next =>
        let w := charge i
        if w ≤ r.val then
          .ask i (fun x => some (⟨r.val - w, (Nat.sub_le _ _).trans_lt r.isLt⟩,next x))
        else
          .ask (.reserve r.val) (fun _ => none)⟩
where
  /-- Read the numerical indices without evaluating their dependent bounds. -/
  charge : Op b c a → ℕ
    | .reserve w => w
    | .draw => 0
    | .scale _ j | .root _ _ j => Schedule.steps (Schedule.tick j.1.val) 10
    | .pin _ _ _ _ i =>
      Schedule.steps (if i.2 then 4 * Schedule.tick i.1.val else Schedule.tick i.1.val) 11
    | .pair _ i .. => Schedule.steps (longClock i.val) 17
    | .flag _ i => Schedule.steps (longClock i.1.val) 17

private theorem clip_charge_eq (i : Op b c a) : clip.charge i = debit i := by
  cases i <;> rfl

theorem Realizes.clip {p : Stepper (panel b c a) A S} {t : Micro b c a A}
    (h : p.Realizes t) (m : Balance V) : (p.clip m).Realizes (trim t m.val) := by
  suffices ∀ z (v : Micro b c a A), Tracks p.step z v →
      ∀ r : Balance V, Tracks (p.clip m).step (some (r,z)) (trim v r.val) from
    this _ _ h m
  intro z v hv
  induction hv with
  | halt hs =>
    intro r
    exact .halt (by unfold Stepper.clip; dsimp only; rw [hs])
  | @ask z i k next hs _ ih =>
    intro r
    by_cases hr : debit i ≤ r.val
    · rw [trim,ite_eq_left hr]
      let r' : Balance V := ⟨r.val - debit i, (Nat.sub_le _ _).trans_lt r.isLt⟩
      exact .ask (next := fun x => some (r',next x))
        (by unfold Stepper.clip; dsimp only; simp only [hs,clip_charge_eq,ite_eq_left hr,r'])
        (fun x => ih x r')
    · rw [trim,ite_eq_right hr]
      exact .ask (next := fun _ => none)
        (by unfold Stepper.clip; dsimp only; simp only [hs,clip_charge_eq,ite_eq_right hr])
        (fun _ => .halt rfl)

theorem clip_state_card [Fintype S] :
    Fintype.card (Option (Balance V × S)) =
      2^(400*Nat.clog 2 (Fintype.card V)) * Fintype.card S + 1 := by
  rw [Fintype.card_option,Fintype.card_prod,Fintype.card_fin]

end PathPrinting.Dialogue.Stepper
