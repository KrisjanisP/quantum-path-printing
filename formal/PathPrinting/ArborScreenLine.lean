module

public import PathPrinting.ArborScreen
public import PathPrinting.ArborDeck

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor.Line

open Physical Ingress

variable {n a : ℕ} {X : Type} (L : Line n a X)

/-- Compile the guard from the same cut-mask suffix read by the bus interpreter. -/
def screen (D : ℕ) (hn : 0 < n) (ha : a+22 ≤ digits n) (h : L.Ready) :
    Guard (digits n) (Screen.Gate (population n) a) (Screen.Store (population n) a) :=
  let b := L.encode D hn ha h (L.front (Nat.clog 2 D) (positive ha)).panel
  let suffix := ((SeedWalk.joinDigits (1+2*(1+digits n)) (maskWidth (population n) a)).symm b).2
  Screen.guard (positive ha) ((maskCodec h.scale ha).get suffix).1

theorem screen_agrees (D : ℕ) (hn : 0 < n) (ha : a+22 ≤ digits n) (h : L.Ready) :
    (L.screen D hn ha h).Agrees (naming n) (L.decode D hn ha h).keep := by
  intro x y
  simp only [screen, Screen.guard_run, decode, interpretBus, maskKeep]

theorem screen_eq (D : ℕ) (hn : 0 < n) (ha : a+22 ≤ digits n) (h : L.Ready) :
    L.screen D hn ha h = Screen.guard (positive ha) L.mask.numbered := by
  simp only [screen, encode, Equiv.symm_apply_apply, FieldCodec.get_put]

end PathPrinting.Forest.Arbor.Line
