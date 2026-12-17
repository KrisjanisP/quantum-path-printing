module

public import PathPrinting.ArborGateRun
public import PathPrinting.ArborGatePins

@[expose] public section
namespace PathPrinting.Physical.LocalBit

variable {d r l : ℕ}

def closeCode (s : Fin 2 → Option (Fin (2^d))) :
    List (SignedGate (Unit ⊕ Fin d) (PinRail d ⊕ Unit)) :=
  around (route Sum.inr (pinCircuit s).code)
    [.sign (closingSign (.input (.inl ())) (.work (.inr ())))]

theorem close_length (s : Fin 2 → Option (Fin (2^d))) :
    (closeCode s).length = 2*(Halo.pins s).cost + 1 := by
  simp only [closeCode,around_length,route,List.length_map,Circuit.length,
    List.length_cons,List.length_nil]

noncomputable def gateClose (s : Fin 2 → Option (Fin (2^d))) (on : Bool)
    (x : Bay d r l → Halo.Booth d → ℝ) (i : Bay d r l) (y : Halo.Booth d) : ℝ :=
  let e := join (pinBank d) single
  SignedGate.run (glue (single on) i.1.1) (closeCode s) (x i ∘ e.symm) (e y)

theorem gateClose_eq (s : Fin 2 → Option (Fin (2^d))) (on : Bool)
    (x : Bay d r l → Halo.Booth d → ℝ) (i : Bay d r l) (y : Halo.Booth d) :
    gateClose s on x i y =
      Halo.closingPulse on (Halo.pins s) (fun j z b => x j (z,b)) i y.1 y.2 := by
  let e := join (pinBank d) single
  let v := glue (single on) i.1.1
  let c := route (Sum.inr (α := Unit)) (pinCircuit s).code
  let f := (Halo.pins s).latch i.1.1
  have h : Flips v c e f := (pinCircuit s).flips Sum.inr v _ rfl
  let p : Sign (Unit ⊕ Fin d) (PinRail d ⊕ Unit) :=
    closingSign (.input (.inl ())) (.work (.inr ()))
  change SignedGate.run v (around c [.sign p]) (x i ∘ e.symm) (e y) = _
  rw [around_run]
  change (if p.value v (run v c (e y)) then -((x i ∘ e.symm)
    (run v c.reverse (run v c (e y)))) else
    (x i ∘ e.symm) (run v c.reverse (run v c (e y)))) = _
  rw [run_reverse,h.acts,Function.comp_apply,Equiv.symm_apply_apply]
  change (if on && !(f.flip y).2 then -x i y else x i y) =
    f.apply (Halo.signAction on) x i y
  rw [Halo.Latch.apply_eq]
  change _ = if !on || (f.flip y).2 then x i y else -x i y
  cases on <;> cases (f.flip y).2 <;> rfl

end PathPrinting.Physical.LocalBit
