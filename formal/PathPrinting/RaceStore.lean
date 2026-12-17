module

public import PathPrinting.SlipStore
public import PathPrinting.PortChoice

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Race
open Paid

/-- The proof that the two endpoints form an edge is erased. The
orientation bit allows recovery without choosing an order on vertices. -/
abbrev Tag (V I : Type) := (V × V) × Bool × I
abbrev Card {V : Type} (D : SimpleGraph V) (I : Type) :=
  {u : Tag V I // D.Adj u.1.1 u.1.2}

variable {V I : Type} {D : SimpleGraph V} {n : ℕ}

def save (a : Badged D I) : Card D I :=
  ⟨(direction D a.1,a.1.2,a.2),by
    change D.Adj (direction D a.1).1 (direction D a.1).2
    rw [← SimpleGraph.mem_edgeSet,← direction_edge]
    exact a.1.1.property⟩

def read (a : Card D I) : Badged D I :=
  ((⟨s(a.val.1.1,a.val.1.2),a.property⟩,a.val.2.1),a.val.2.2)

theorem read_save (a : Badged D I) : read (save a) = a := by
  exact Prod.ext (Prod.ext (Subtype.ext (direction_edge a.1).symm) rfl) rfl

abbrev Pair {V : Type} (D : SimpleGraph V) (I : Type) := Card D I × Card D I

/-- The second invocation consumes the same two contenders and needs
one extra stub for the already completed invocation. -/
def decidePair (z : Pair D I) (s t : Stub n) : Badged D I :=
  match shorter (Stub.read s) (Stub.read t) with
  | none => read z.1
  | some r => if r.left then read z.1 else if r.right then read z.2 else read z.1

variable [Fintype V] {call : Backup D}

def compare (n : ℕ) (call : Backup D) (z : Pair D I) : Paid (Badged D I) :=
  let e := (read z.1).1.1
  let f := (read z.2).1.1
  ((call e f e).send (Stub.save n)).seq fun s =>
    ((call e f f).send (Stub.save n)).send (decidePair z s)

theorem compare_eq (h : FitsCall n call) (a b : Badged D I) :
    compare n call (save a,save b) = badgeDuel call a b := by
  simp only [compare,read_save,seq_send,send_send,badgeDuel]
  apply Paid.seq_congr
  intro s j hs
  have hl := h _ _ _ (s,j) hs
  unfold send PMF.map
  apply Paid.bind_support
  rintro ⟨t,k⟩ ht
  have hr := h _ _ _ (t,k) ht
  dsimp only at hl hr
  simp only [Function.comp_apply,decidePair,hl,hr,read_save]
  cases shorter s t <;> rfl

def duel (call : Backup D) (a b : Card D I) : Paid (Card D I) :=
  (badgeDuel call (read a) (read b)).send save

theorem play_eq (call : Backup D) (p : Paid (Option (Badged D I))) (m : ℕ) :
    (playFresh (duel call) (p.send (Option.map save)) m none).send (Option.map read) =
      playFresh (badgeDuel call) p m none := by
  have he := playFresh_map save (cmp := badgeDuel call) (cmp' := duel call)
    (fun a b => by simp only [duel,read_save]) p m none
  rw [Option.map_none] at he
  rw [he,send_send]
  have h : (fun a : Option (Badged D I) => (a.map save).map read) = id := by
    funext a
    cases a <;> simp [read_save]
  rw [h]
  simp [send]
  exact PMF.map_id _

end PathPrinting.Electrical.Race
