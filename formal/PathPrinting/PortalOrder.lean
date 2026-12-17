module

public import PathPrinting.PortalDesk

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Portal
open Kruskal Electrical SimpleGraph Balls Paid Inspection

variable {c : Sheet} {n : ℕ} [NeZero n] (s : c.Station n) (C : Dial (Fin n))
    (G : SimpleGraph (Fin n))

theorem stable_arcs (es : List (Sym2 (Fin n))) (arcs : List (Arc (Fin n) (c.Seed n))) :
    Scribe.Stable (step s C G) (.todo es arcs) (arcs.length*(c.ticks n+2)+1)
      (showArcs s C G es arcs) := by
  induction arcs with
  | nil =>
    intro i hi
    cases i with
    | zero => simp at hi
    | succ i => rw [Scribe.run_succ,step,ret_seq,Scribe.respond,showArcs]
  | cons a rest ih =>
    intro i hi
    rw [List.length_cons,Nat.succ_mul] at hi
    obtain _|i := i
    · omega
    rcases a with ⟨u,v,_|z⟩
    · rw [Scribe.run_succ,step,ret_seq,Scribe.respond,showArcs,ih i (by omega)]
    · let m := s.machine C (sub G es) z
      have he := ih.join m.replay (Desk.run es rest z) (fun _ => rfl) (fun _ _ => rfl)
        (c.ticks n) [m.beginAt c.l u v]
      have ht : m.limit c.l = c.ticks n := by
        unfold Gauge.limit
        rw [Fintype.card_fin]
        rfl
      rw [Scribe.run_succ,step,ret_seq,Scribe.respond_none,showArcs,Sheet.Station.print,
        Gauge.print,ht]
      exact he i (by omega)

/-- The command machine implements the observed law, with no delay
between a successful leg's halt and its continuation. -/
theorem stable (a b : Fin n) :
    Scribe.Stable (step s C G) (.boot a b) (ticks c n) (film s C G a b) := by
  intro i hi
  unfold ticks at hi
  obtain _|i := i
  · omega
  rw [Scribe.run_succ,step,seq_send,film]
  congr 1
  funext y
  cases y with
  | none => rfl
  | some p =>
    rw [beginPlan,showPlan]
    split
    · rename_i h
      rw [Scribe.respond_none]
      exact stable_arcs s C G p.1 p.2 i
        ((Nat.add_le_add_right (Nat.mul_le_mul_right _ h.2) _).trans (by omega))
    · rfl

theorem print_eq (a b : Fin n) : print s C G a b = film s C G a b :=
  stable s C G a b _ le_rfl

end PathPrinting.Blocks.Portal
