module

public import PathPrinting.PortRow
public import PathPrinting.PortAdmit

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Dial
open Paid SimpleGraph

variable {V I : Type} [Fintype V] (C : Dial V) (D : SimpleGraph V)
  (x y : V) (R : Rules) (b : Batch)

/-- Throw away the calibration row. Each fresh candidate supplies its
own slot and both dry calls see only the corresponding edge identities. -/
def portChoice (F : Feed V I) (L : ℕ) (call : Backup D) : Paid (Option (Arrow V I)) :=
  (C.portCut D x y F R b).seq fun z =>
    match z.1 with
    | none => ret none
    | some w =>
      (playFresh (badgeDuel call) (C.portEntry D x y R b F L w) b.count none).send
        (Option.map Stamped.emit)

theorem portChoice_eq [DecidableEq V] {F : Feed V I} {f : V → V → I} {l : List I}
    {a : Fetch V I} (h : Reads F D f) (ha : Numbering D a f) (hl : ∀ i, i ∈ l)
    (L : ℕ) (call : Backup D) :
    C.portChoice D x y R b F L call =
      (C.countedChoice D x y R b L call).send (locate l a) := by
  rw [portChoice,countedChoice,C.portCut_eq D x y h,send_seq]
  congr 1
  apply funext
  rintro ⟨_|w,t⟩
  · exact (send_ret none (locate l a)).symm
  · dsimp only
    rw [C.portEntry_eq D x y R b h]
    have he := playFresh_map (Stamped.mark f : Contender D → Badged D I)
      (cmp' := badgeDuel call) (cmp := duel call)
      (badgeDuel_map call (Stamped.index f)) (C.countedEntry D x y R b L w) b.count none
    rw [Option.map_none] at he
    rw [he,send_send,send_send]
    congr 1
    exact funext (Stamped.locate_mark ha hl)

end PathPrinting.Electrical.Dial
