module

public import PathPrinting.TimerProgram
public import PathPrinting.BitCache

@[expose] public section
namespace PathPrinting.Timer.Chip
open Bits

variable {d w : ℕ}

abbrev Memory (d w : ℕ) := Deck (slots d) w
def lineSize (d w : ℕ) := slots d * w
def rate (d w : ℕ) := lineSize d w + layers w * lineSize d w

/-- Choose the three blocks before specifying any data, deadlines or
program. The other buffer may contain any bits on entry. -/
structure Design (d w : ℕ) where
  block : Op → Block (slots d) w
  length : ∀ op a, (block op).cost a = layers w * lineSize d w
  run : ∀ op s a, live a = pattern s → live ((block op).fire a) = pattern (step op s)

/-- Generate all addresses and gates from the two dimensions. Padding
uses ordinary copy gates, including the unused arithmetic time on pop. -/
def compile (d : ℕ) (hw : 0 < w) : Design d w where
  block op := ((program d w op).pad (layers w)).assemble
  length op a := by
    rw [Program.assemble_cost,Program.pad_length _ (program_length d w op)]
    rfl
  run op s a ha := by rw [Program.assemble_live,ha,Program.pad_run,program_run hw]

theorem load_pattern (x : BitVec w) (s : File d w) (a : Memory d w) (h : live a = pattern s) :
    live ((load (slots d) x).fire a) = pattern {s with arg := x} := by
  funext ⟨⟨j,hj⟩,i⟩
  rw [load_live,h]
  cases j with
  | zero => simp [pattern,encode,layout,image]; rfl
  | succ j =>
    let f : File d w → File d w := fun p => {p with arg := x}
    change (if j+1 = 0 then _ else _) = pattern (f s) _
    rw [← encode_image f]
    have hf : image f = (fun _ => x) :: (layout d w).tail := rfl
    rw [hf]
    simp [pattern,layout,image,encode]

namespace Design
variable (c : Design d w)

/-- Load just word zero, then run one fixed block. Even a pop pays for
the operand load. Both parts copy every other live bit when needed. -/
def exec (op : Op) (x : BitVec w) (a : Memory d w) :=
  (c.block op).fast ((load (slots d) x).fast a)

def writes (op : Op) (x : BitVec w) (a : Memory d w) :=
  let l := load (slots d) x
  l.cost a + (c.block op).cost (l.fire a)

theorem writes_eq (op : Op) (x : BitVec w) (a : Memory d w) :
    c.writes op x a = rate d w := by
  rw [writes,load_cost,c.length]
  rfl

theorem exec_eq (op : Op) (x : BitVec w) (s : File d w) (a : Memory d w)
    (h : live a = pattern s) :
    live (c.exec op x a) = pattern (step op {s with arg := x}) := by
  rw [exec,Block.fast_eq,Block.fast_eq]
  exact c.run op _ _ (load_pattern _ _ _ h)

end Design

def answer (a : Memory d w) :=
  if h : 0 < w then live a (⟨1,by unfold slots; omega⟩,⟨0,h⟩) else false

def residual (a : Memory d w) : ℕ :=
  (BitVec.iunfoldr (fun i _ => ((),live a (⟨2,by unfold slots; omega⟩,i))) ()).2.toNat

theorem answer_eq (hw : 0 < w) (s : File d w) (a : Memory d w) (h : live a = pattern s) :
    answer a = s.bit := by
  rw [answer,dite_eq_left hw,h]
  change (flag w File.bit s).getLsbD 0 = s.bit
  simp [flag,hw]

theorem residual_eq (s : File d w) (a : Memory d w) (h : live a = pattern s) :
    residual a = s.room.toNat := by
  unfold residual
  apply congrArg BitVec.toNat
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.iunfoldr_getLsbD (state := fun _ => ()) (i := (⟨i,hi⟩ : Fin w)) (by intros; rfl)]
  rw [h]
  rfl

theorem memory_card (d w : ℕ) : Fintype.card (Memory d w) = 2^(1+2*lineSize d w) := by
  rw [Fintype.card_prod,Fintype.card_bool,duo_card,Nat.pow_add,Nat.pow_one]
  rfl

end PathPrinting.Timer.Chip
