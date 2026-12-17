module

public import PathPrinting.ArborRowIssue
public import PathPrinting.ArborRowSchedule

@[expose] public section
namespace PathPrinting.Bits.Schedule

variable {S : Type} {w : ℕ}

def paddedLine (p : Schedule w) (i : ℕ) : Line 6 w :=
  if i < p.len then p.line i else identityLine

def block (p : Schedule w) (t : ℕ) : Block 6 w :=
  (p.program.pad t).assemble

theorem block_len (p : Schedule w) {t : ℕ} (ht : p.len ≤ t) (b : Bool) :
    ((p.block t).code b).length = t * 6 * w := by
  have h := Program.assemble_cost (p.program.pad t) (b, fun _ _ => false)
  change ((p.block t).code b).length = (p.program.pad t).length * (6 * w) at h
  rw [p.program.pad_length (p.length.trans_le ht), ← Nat.mul_assoc] at h
  exact h

theorem block_runs {p : Schedule w} {A B : Bank S w} (hp : p.Runs A B) (t : ℕ)
    (s : S) (src : Bool) (m : Duo 6 w) (hm : m src = encode 6 A s) :
    ((p.block t).code src).run m ((p.block t).out src) = encode 6 B s := by
  change live ((p.program.pad t).assemble.fire (src, m)) = _
  rw [Program.assemble_live]
  change (p.program.pad t).run (m src) = _
  rw [hm, Program.pad_run]
  exact hp s

theorem block_out (p : Schedule w) {t : ℕ} (ht : p.len ≤ t) (src : Bool) :
    (p.block t).out src = parity src t := by
  rw [block, Program.assemble_out, p.program.pad_length (p.length.trans_le ht)]

end PathPrinting.Bits.Schedule
