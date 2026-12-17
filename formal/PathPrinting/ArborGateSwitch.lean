module

public import PathPrinting.ArborGatePins
public import PathPrinting.ArborSwitch

@[expose] public section
namespace PathPrinting.Physical.LocalBit

set_option synthInstance.maxSize 512

variable {w : ℕ}

abbrev SwitchRail (w : ℕ) := Fin w ⊕ Fin w ⊕ Rail w

def switchBank (w : ℕ) : Switch.Label w ≃ Bits (SwitchRail w) :=
  join (Equiv.refl _) (join (Equiv.refl _) (rail w))

/-- In the fixed scan the pattern bit is a circuit constant. In the
pick scan it is read from the preserved pick bank. -/
def switchGate (I : Type) (home : Word w) : Switch.Gate w → Gate I (SwitchRail w)
  | .step src i =>
    ⟨.inr (.inr (.inl i.succ)),
      ⟨![.work (.inr (.inr (.inl i.castSucc))), .work (.inr (.inl i)),
          (match src with | .fixed => .low | .readPick => .work (.inl i)), .low, .low],
        fun y => y 0 || (y 1 ^^ (match src with | .fixed => home i | .readPick => y 2))⟩,
      by
        have h : (Source.work (.inr (.inr (.inl i.castSucc))) : Source I (SwitchRail w)) ≠
            .work (.inr (.inr (.inl i.succ))) := by
          intro e
          have he := congrArg Fin.val
            (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (Source.work.inj e))))
          simp at he
        intro k
        cases src <;> fin_cases k <;> first | exact h | simp⟩
  | .copy =>
    Gate.unary (.inr (.inr (.inr ()))) (.work (.inr (.inr (.inl (Fin.last w)))))
      id (by simp)
  | .flip i =>
    Gate.binary (.inr (.inl i)) (.work (.inr (.inr (.inr ())))) (.work (.inl i))
      (fun t q => t && (home i ^^ q)) (by simp) (by simp)

theorem switch_act {I : Type} (home : Word w) (x : Bits I) (g : Switch.Gate w)
    (z : Switch.Label w) :
    (switchGate I home g).act x (switchBank w z) = switchBank w (g.act home z) := by
  obtain ⟨q,a,s,t⟩ := z
  cases g with
  | step src i =>
    cases src <;> funext j <;> rcases j with j | (j | (j | ⟨⟩)) <;>
      simp [Gate.act, switchGate, Probe.value, Source.get, Function.update_apply,
        switchBank, rail, join, glue, single, Switch.Gate.act, Switch.Source.pattern]
  | copy =>
    rw [switchGate, Gate.unary_act]
    funext j
    rcases j with j | (j | (j | ⟨⟩)) <;>
      simp [Source.get, switchBank, rail, join, glue, single, Switch.Gate.act]
  | flip i =>
    rw [switchGate, Gate.binary_act]
    funext j
    rcases j with j | (j | (j | ⟨⟩)) <;>
      simp [Source.get, Function.update_apply, switchBank, rail, join, glue, single,
        Switch.Gate.act]

end PathPrinting.Physical.LocalBit
