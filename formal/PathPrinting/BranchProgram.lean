module

public import PathPrinting.BranchStep
public import PathPrinting.QueryTrace

@[expose] public section
noncomputable section
namespace PathPrinting.Deferred.Press
open Adversary
variable {I A H B C V : Type} [Fintype I] [Fintype B]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (p : Press I A H B C V)
    {t T : ℕ}

def printed (T : ℕ) (d : Shelf B T) : List V := (p.record d.2).2

def initial (T : ℕ) : Joint I (Shelf B T) H :=
  pack (store (Nat.zero_le T)) (fun l : Log B 0 => p.prepare (l 0))

theorem initial_norm (T : ℕ) : ∑ i, ‖p.initial T i‖^2 = 1 := by
  rw [initial,pack_norm]
  exact (log_zero (fun b => ‖p.prepare b‖^2)).trans p.normalized

variable [FiniteDimensional ℂ H]

/-- Every result history has a separate sector. The final test groups
sectors by the string they printed, without recombining amplitudes. -/
def circuit (T : ℕ) :
    Circuit I A (Bank (Shelf B T) H) (Joint I (Shelf B T) H) (List V) where
  oracle := p.oracle T
  start := (p.initial T).ofLp
  start_norm := p.initial_norm T
  step t v := (p.step T t (WithLp.toLp 2 v)).ofLp
  step_inner t v u := by
    have h := (p.step T t).inner_map_map (WithLp.toLp 2 v) (WithLp.toLp 2 u)
    rw [PiLp.inner_apply,PiLp.inner_apply] at h
    exact h
  yes := yes (p.printed T)
  no := no (p.printed T)
  readout_inner := read_inner (p.printed T)
  exclusive := exclusive (p.printed T)

theorem state (h : t ≤ T) (o : I → A) :
    (p.circuit T).state t o = (pack (store h) (p.branch o t)).ofLp := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hl := Nat.lt_of_succ_le h
    rw [Circuit.state,ih hl.le]
    change (p.step T t (WithLp.toLp 2 (fun i =>
      p.oracle T (o i) (pack (store hl.le) (p.branch o t) i)))).ofLp = _
    rw [p.oracle_pack,WithLp.toLp_ofLp,p.step_pack hl]
    rfl

theorem accepts [DecidableEq V] (T : ℕ) (o : I → A) (w : List V) :
    ‖(p.circuit T).yes w ((p.circuit T).state T o)‖^2 =
      ∑ l : Log B T, if (p.record l).2 = w then ‖p.branch o T l‖^2 else 0 := by
  rw [p.state le_rfl]
  exact pack_read (store le_rfl) _ (p.printed T) w

end PathPrinting.Deferred.Press
