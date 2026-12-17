module

public import PathPrinting.GramStep

@[expose] public section
noncomputable section
namespace PathPrinting.Deferred.Panel.Valid
open Adversary
variable {I X A Y R : Type} [Fintype I] [Fintype X] [Fintype Y] [Nonempty X]
    {T : ℕ} {o : X → I → A} {v : Place I X T → Room I X Y T}
    (h : Valid o v) (out : Y → R)

def circuit : Circuit I A (Room I X Y T) (Bank I (Room I X Y T)) R where
  oracle := h.oracle
  start i := v (false,0,Classical.arbitrary X,i)
  start_norm := h.mass false 0 _
  step t u := (h.gate t (WithLp.toLp 2 u)).ofLp
  step_inner t a b := by
    have he := (h.gate t).inner_map_map (WithLp.toLp 2 a) (WithLp.toLp 2 b)
    rw [PiLp.inner_apply,PiLp.inner_apply] at he
    exact he
  yes := yes out
  no := no out
  readout_inner := read_inner out
  exclusive := exclusive out

theorem state (x : X) (t : ℕ) (ht : t ≤ T) :
    (h.circuit out).state t (o x) = fun i => v (false,⟨t,Nat.lt_succ_of_le ht⟩,x,i) := by
  induction t with
  | zero => exact funext fun i => h.start _ _ i
  | succ t ih =>
    rw [Circuit.state,ih (by omega)]
    exact congrArg WithLp.ofLp (h.realizes ⟨t,ht⟩ x)

theorem correct [DecidableEq R] (x : X) (r : R) :
    (h.circuit out).Wins T (o x) r ↔ 2/3 ≤ score out v x r := by
  rw [Circuit.Wins,h.state out x T le_rfl]
  change _ ≤ ‖yes out r (fun i => v (false,Fin.last T,x,i))‖^2 ↔ _
  rw [yes_norm]
  rfl

end PathPrinting.Deferred.Panel.Valid
