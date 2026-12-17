module

public import PathPrinting.PinPrepare

@[expose] public section
namespace PathPrinting.Physical
variable {d : ℕ}

/-- Linear scan of the actual address bits. No distinctness promise
is needed to run it; equal words give no usable clearing tap. -/
def tapSearch (a : Bool → Word d) :=
  (List.finRange d).find? fun i => a false i ≠ a true i

theorem tapSearch_some (a : Bool → Word d) :
    (tapSearch a).isSome ↔ a false ≠ a true := by
  simp [tapSearch,List.find?_isSome,Function.ne_iff]

def tapIndex (a : Bool ↪ Word d) : Fin d :=
  (tapSearch a).get ((tapSearch_some a).mpr (a.injective.ne (by decide)))

theorem tapIndex_diff (a : Bool ↪ Word d) :
    a false (tapIndex a) ≠ a true (tapIndex a) := by
  have h : tapSearch a = some (tapIndex a) := (Option.some_get _).symm
  exact of_decide_eq_true (List.find?_some
    (p := fun i => decide (a false i ≠ a true i)) h)

def scanPair (a : Bool ↪ Word d) (neg : Bool) : PinProgram d :=
  .pair a (tapIndex a) neg

theorem scanPair_run (a : Bool ↪ Word d) (neg : Bool) :
    (scanPair a neg).run =
      Ripple.inject (parked a) (fun b => Slots.scale * Slots.signs (signOf neg) b) :=
  PinProgram.pair_eq _ _ (tapIndex_diff a) neg

end PathPrinting.Physical
