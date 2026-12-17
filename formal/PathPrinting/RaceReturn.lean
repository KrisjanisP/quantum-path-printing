module

public import PathPrinting.RaceFrame

@[expose] public section
namespace PathPrinting.Electrical.Race
open Paid

variable {V I : Type} {n : ℕ} {D : SimpleGraph V}

/-- Compare the two bounded lengths. Use the first walk on a tie.
The left occurrence takes precedence on the chosen walk. -/
def best : Stub n → Stub n → Stub n
  | none, t => t
  | s, none => s
  | some s, some t => if s.1 ≤ t.1 then some s else some t

theorem best_read (s t : Stub n) :
    Stub.read (best s t) = shorter (Stub.read s) (Stub.read t) := by
  rcases s with _ | ⟨i,l,r⟩ <;> rcases t with _ | ⟨j,l',r'⟩
  · rfl
  · rfl
  · rfl
  · by_cases h : i.val ≤ j.val <;> simp [best,Stub.read,shorter,Fin.le_def,h]

def choose (a b : Tag V I) (s t : Stub n) : Tag V I :=
  match best s t with
  | none => a
  | some (_,l,r) => if l then a else if r then b else a

/-- A failed first return still switches to the second deletion. -/
def advance (d : Duel V I n) (t : Stub n) : Duel V I n ⊕ Tag V I :=
  match d.2.2 with
  | none => .inl (d.1,d.2.1,some t)
  | some s => .inr (choose d.1 d.2.1 s t)

theorem first (z : Pair D I) (s : Stub n) :
    advance (tags z none) s = .inl (tags z (some s)) := rfl

theorem second (a b : Badged D I) (s t : Stub n) :
    let z := (save a,save b)
    advance (tags z (some s)) t = .inr (save (decidePair z s t)).val := by
  change Sum.inr (choose (save a).val (save b).val s t) = _
  simp only [choose,decidePair,← best_read,read_save]
  rcases best s t with _ | ⟨i,l,r⟩
  · rfl
  · cases l <;> cases r <;> rfl

noncomputable section
variable [Fintype V] {call : Backup D}

/-- One cell drives both returns. The data in the result are just the
winning endpoint pair, orientation bit and original slot. -/
def returns (n : ℕ) (call : Backup D) (a b : Badged D I) :=
  let z := (save a,save b)
  ((call a.1.1 b.1.1 a.1.1).send (Stub.save n)).seq fun s =>
    let v := advance (tags z none) s
    ((call a.1.1 b.1.1 b.1.1).send (Stub.save n)).send fun t =>
      v.elim (fun d => advance d t) Sum.inr

theorem returns_eq (h : FitsCall n call) (a b : Badged D I) :
    returns n call a b = (badgeDuel call a b).send (fun c => .inr (save c).val) := by
  rw [← compare_eq h a b,returns,compare,send_seq]
  simp only [read_save,first,Sum.elim_inl,second,send_send]

end
end PathPrinting.Electrical.Race
