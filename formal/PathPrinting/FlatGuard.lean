module

public import PathPrinting.FlatCredit
public import PathPrinting.FlatCost

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Dispatch

open Flat
variable {V : Type} [Fintype V] {a : ℕ}
  {G : SimpleGraph V} {s t : V} {hr : G.Reachable s t} {c : V → ℕ}
  {r : Dispatch V a} {φ : StreamState V a → ℕ}

theorem Realizes.checked (h : r.Realizes hr c)
    (hc : Scribe.Amortized (streamStep hr a c) φ) (F B : ℕ) :
    Checked (r.code F B) r.invariant bank (credit φ) := by
  rintro ⟨x,k,b,_ | ⟨z,u,m⟩⟩ hi
  · rw [code]
    split
    · simp [Sound,bank,credit]
    · exact startOp_sound (fun _ hz => h.open_move hi hz)
  · rw [code]
    have hv : (r.table x (balance V b.val) z).Residual b.val u m.val := hi.2.2
    cases he : (r.table x (balance V b.val) z).step u with
    | halt o => exact h.commit_sound hc hi he
    | spend w v =>
      obtain ⟨hw,hp,_⟩ := hv.valid.spend he
      rw [localOp,ite_eq_left hw]
      exact paid_move hi hw hp (hv.spend he)
    | ask p w ok next =>
      obtain ⟨hw,hp,_⟩ := hv.valid.ask he
      rw [localOp,ite_eq_left hw]
      exact ⟨hw,fun _ hy => paid_move hi hw hp (hv.ask he hy)⟩

end PathPrinting.Forest.Dispatch
