module

public import PathPrinting.PortFetch

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Dial
open SimpleGraph Forest Paid

variable {V I : Type} [Fintype V] (C : Dial V) (D : SimpleGraph V)
  (x y : V) (R : Rules) (b : Batch)

def portEntry (F : Feed V I) (L w : ℕ) : Paid (Option (Badged D I)) :=
  let probe := (C.pickUp D x y F (2^b.K) b.drawPrice).seq fun
    | none => ret none
    | some z => (C.countProbe (D.deleteEdges {z.1.val}) x y (2^b.K)).send fun a =>
      if Board.atMost C.P.shots L w a.val then some z else none
  probe.seq fun
    | none => ret none
    | some z => (C.qualify D x y (2^b.K) R (some z.1)).send fun judgement =>
      (survives judgement).map (fun s => Stamped.choose z s.2)

theorem portEntry_eq {F : Feed V I} {f : V → V → I} (h : Reads F D f)
    (L w : ℕ) :
    C.portEntry D x y R b F L w =
      (C.countedEntry D x y R b L w).send (Option.map (Stamped.mark f)) := by
  simp only [portEntry, countedEntry, send_seq, seq_assoc, C.pickUp_eq D x y h,
    seq_send]
  congr 1
  funext draw
  cases draw with
  | none => simp [ret_seq, send_ret, qualify, survives]
  | some e =>
    simp only [Option.map_some, seq_send, send_send]
    congr 1
    funext a
    by_cases ha : Board.atMost C.P.shots L w a.val = true
    · simp only [ha, ite_true, Stamped.tag]
      simp only [qualify, send_seq, screenEnd, send_send]
      congr 1
      funext bit
      congr 1
      funext passed
      cases passed
      · rfl
      · simpa only [survives, Option.map_some, Option.some.injEq, Stamped.tag] using
          Stamped.choose_tag f e bit
    · simp [ha, qualify, send_ret, survives]

end PathPrinting.Electrical.Dial
