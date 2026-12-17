module

public import PathPrinting.BitSerial

@[expose] public section
namespace PathPrinting.Bits

variable {d w : ℕ}

abbrev Deck (d w : ℕ) := Bool × Duo d w
def live (a : Deck d w) := a.2 a.1

structure Block (d w : ℕ) where
  code : Bool → Code d w
  out : Bool → Bool

def Block.fire (q : Block d w) (a : Deck d w) : Deck d w :=
  (q.out a.1, Code.run (q.code a.1) a.2)

def Block.cost (q : Block d w) (a : Deck d w) := (q.code a.1).length

def identityLine : Line d w :=
  fun p => ⟨.read p, .read p, .read p, fun a _ _ => a⟩

private theorem identityLine_eval (b : Buffer d w) : identityLine.eval b = b := by
  funext p
  rfl

theorem replicate_identity (n : ℕ) (b : Buffer d w) :
    Program.run (List.replicate n identityLine) b = b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Program.run (List.replicate n identityLine) (identityLine.eval b) = b
    rw [identityLine_eval, ih]

def lineBlock (l : Line d w) : Block d w := ⟨l.issue, Bool.not⟩

private theorem lineBlock_cost (l : Line d w) (a : Deck d w) :
    (lineBlock l).cost a = d*w := by
  exact l.issue_length a.1

private theorem lineBlock_live (l : Line d w) (a : Deck d w) :
    live ((lineBlock l).fire a) = l.eval (live a) := by
  exact l.issue_run a.1 a.2

def loadLine (d : ℕ) {w : ℕ} (x : BitVec w) : Line d w :=
  fun p => ⟨if p.1.val = 0 then .const (x.getLsbD p.2.val) else .read p,
    .const false, .const false, fun a _ _ => a⟩

def load (d : ℕ) {w : ℕ} (x : BitVec w) : Block d w :=
  lineBlock (loadLine d x)

theorem load_cost (x : BitVec w) (a : Deck d w) : (load d x).cost a = d*w :=
  lineBlock_cost _ _

theorem load_live (x : BitVec w) (a : Deck d w) (j : Fin d) (i : Fin w) :
    live ((load d x).fire a) (j,i) =
      if j.val = 0 then x.getLsbD i.val else live a (j,i) := by
  rw [load, lineBlock_live]
  by_cases h : j.val = 0 <;> simp [Line.eval, loadLine, Cell.eval, Tap.eval, h]

def bootLine (x : Buffer d w) : Line d w :=
  fun p => ⟨.const (x p), .const false, .const false, fun a _ _ => a⟩

def bootBlock (x : Buffer d w) : Block d w := lineBlock (bootLine x)

theorem bootBlock_cost (x : Buffer d w) (a : Deck d w) :
    (bootBlock x).cost a = d*w := lineBlock_cost _ _

theorem bootBlock_live (x : Buffer d w) (a : Deck d w) :
    live ((bootBlock x).fire a) = x := by
  rw [bootBlock, lineBlock_live]
  rfl

end PathPrinting.Bits
