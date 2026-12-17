module

public import PathPrinting.ArborGateSwitch
public import PathPrinting.ArborSelector

@[expose] public section
namespace PathPrinting.Physical.LocalBit

set_option synthInstance.maxSize 512

variable {u p : ℕ}

abbrev SelectRail (u p : ℕ) := Rail u ⊕ SwitchRail (u+p)

def selectBank (u p : ℕ) : Selector.Label u p ≃ Bits (SelectRail u p) :=
  join (rail u) (switchBank (u+p))

abbrev SelectIn (u p : ℕ) := Fin u ⊕ Unit ⊕ Fin u ⊕ Fin p

def selectIn (x : Selector.Input u p) : Bits (SelectIn u p) :=
  glue (binaryWord x.1) (glue (single x.2.1) (glue x.2.2.1 x.2.2.2))

def selectComparePlace (u p : ℕ) : Place (Fin u) (Rail u) (SelectIn u p) (SelectRail u p) :=
  ⟨Sum.inl, Sum.inl_injective, fun i => .input (.inl i), by intros; simp⟩

private theorem selectCompare_fits (x : Selector.Input u p) (w : Bits (SwitchRail (u+p))) :
    (selectComparePlace u p).Fits (binaryWord x.1) (selectIn x) (fun z => glue z w) := by
  refine ⟨fun _ _ => rfl, fun _ _ => rfl, ?_⟩
  rintro z z' (j|l) h
  · exact False.elim (h j rfl)
  · rfl

/-- In the head the predicate and enable choose one of two input bits.
The suffix is copied independently of either flag. -/
def selectPickGate : Fin (u+p) → Gate (SelectIn u p) (SelectRail u p) :=
  Fin.addCases
    (fun i => ⟨.inr (.inl (i.castAdd p)),
      ⟨![.input (.inr (.inl ())), .work (.inl (.inr ())),
          .input (.inl i), .input (.inr (.inr (.inl i))), .low],
        fun y => if y 0 && y 1 then y 2 else y 3⟩,
      by intro k; fin_cases k <;> simp⟩)
    (fun i => Gate.unary (.inr (.inl (i.natAdd u)))
      (.input (.inr (.inr (.inr i)))) id (by simp))

def selectGate (home : Word (u+p)) : Selector.Gate u p → Gate (SelectIn u p) (SelectRail u p)
  | .compare g => (ripple g).mount (selectComparePlace u p)
  | .toggle => Gate.unary (.inl (.inr ())) .low (fun _ => true) (by simp)
  | .select i => selectPickGate i
  | .switch g => (switchGate (SelectIn u p) home g).mount (right _ _ _)

theorem select_act (home : Word (u+p)) (x : Selector.Input u p) (g : Selector.Gate u p)
    (z : Selector.Label u p) :
    (selectGate home g).act (selectIn x) (selectBank _ _ z) =
      selectBank _ _ (g.act home x z) := by
  obtain ⟨c,l⟩ := z
  cases g with
  | compare g =>
    exact ((selectCompare_fits x (switchBank _ l)).act (ripple g) (rail _ c)).trans
      (congrArg (fun v => glue v (switchBank _ l)) (ripple_act x.1 g c))
  | toggle =>
    obtain ⟨s,t⟩ := c
    rw [selectGate, Gate.unary_act]
    funext j
    rcases j with (j | ⟨⟩) | j <;>
      simp [selectBank, rail, join, glue, single, Selector.Gate.act]
  | select i =>
    obtain ⟨q,a,s⟩ := l
    induction i using Fin.addCases with
    | left i =>
      rw [selectGate, selectPickGate, Fin.addCases_left]
      funext j
      rcases j with j | (j | j) <;>
        simp [Gate.act, Probe.value, Source.get, Function.update_apply, selectBank, switchBank,
          rail, join, glue, single, selectIn, binaryWord, Selector.Gate.act,
          Selector.selectBit, Fin.append_left]
    | right i =>
      rw [selectGate, selectPickGate, Fin.addCases_right, Gate.unary_act]
      funext j
      rcases j with j | (j | j) <;>
        simp [Source.get, Function.update_apply, selectBank, switchBank, join, glue,
          selectIn, Selector.Gate.act, Selector.selectBit, Fin.append_right]
  | switch g =>
    exact ((right_fits (selectIn x) (rail _ c)).act (switchGate _ home g) (switchBank _ l)).trans
      (congrArg (glue (rail _ c)) (switch_act home (selectIn x) g l))

end PathPrinting.Physical.LocalBit
