module

public import PathPrinting.BitAssembly

@[expose] public section
namespace PathPrinting.Bits

/-- An indexed six-bank program. Only line indices below `len` are used. -/
structure Schedule (w : ℕ) where
  len : ℕ
  line : ℕ → Line 6 w

namespace Schedule

variable {S : Type} {w : ℕ}

def program (p : Schedule w) : Program 6 w :=
  (List.range p.len).map p.line

def single (g : Line 6 w) : Schedule w :=
  ⟨1, fun _ => g⟩

def seq (p q : Schedule w) : Schedule w :=
  ⟨p.len + q.len, fun i => if i < p.len then p.line i else q.line (i - p.len)⟩

def loop (n t : ℕ) (f : ℕ → Schedule w) : Schedule w :=
  ⟨n * t, fun i => (f (i / t)).line (i % t)⟩

def Runs (p : Schedule w) (A B : Bank S w) : Prop :=
  ∀ s, p.program.run (encode 6 A s) = encode 6 B s

theorem length (p : Schedule w) : p.program.length = p.len := by
  simp [program]

theorem single_runs {g : Line 6 w} {A B : Bank S w}
    (h : ∀ s, Line.eval g (encode 6 A s) = encode 6 B s) : (single g).Runs A B := by
  intro s
  exact h s

theorem seq_program (p q : Schedule w) :
    (p.seq q).program = p.program ++ q.program := by
  simp only [program, seq, List.range_add, List.map_append, List.map_map]
  apply congrArg₂ List.append
  · apply List.map_congr_left
    intro i hi
    exact ite_eq_left (List.mem_range.mp hi)
  · apply List.map_congr_left
    intro i _
    change (if p.len + i < p.len then p.line (p.len + i) else q.line (p.len + i - p.len)) =
      q.line i
    rw [ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right p.len i)), Nat.add_sub_cancel_left]

theorem Runs.seq {p q : Schedule w} {A B C : Bank S w}
    (hp : p.Runs A B) (hq : q.Runs B C) : (p.seq q).Runs A C := by
  intro s
  rw [seq_program, Program.run_append, hp s]
  exact hq s

theorem loop_succ (n t : ℕ) (f : ℕ → Schedule w) (ht : (f n).len = t) :
    (loop (n + 1) t f).program = (loop n t f).program ++ (f n).program := by
  simp only [program, loop, ht, Nat.succ_mul, List.range_add, List.map_append, List.map_map]
  apply congrArg₂ List.append rfl
  apply List.map_congr_left
  intro i hi
  have hit : i < t := List.mem_range.mp hi
  have htpos : 0 < t := Nat.zero_lt_of_lt hit
  change (f ((n * t + i) / t)).line ((n * t + i) % t) = (f n).line i
  have hd : (n * t + i) / t = n := by
    rw [Nat.mul_comm n t, Nat.mul_add_div htpos, Nat.div_eq_of_lt hit, Nat.add_zero]
  have hm : (n * t + i) % t = i := by
    rw [Nat.add_comm (n * t) i, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hit]
  rw [hd, hm]

theorem loop_runs (n t : ℕ) (f : ℕ → Schedule w) (A : ℕ → Bank S w)
    (h : ∀ i, i < n → (f i).len = t ∧ (f i).Runs (A i) (A (i + 1))) :
    (loop n t f).Runs (A 0) (A n) := by
  induction n with
  | zero =>
    intro s
    simp [loop, program, Program.run]
  | succ n ih =>
    have hn := h n (Nat.lt_succ_self n)
    have hp := ih (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self n)))
    intro s
    rw [loop_succ n t f hn.1, Program.run_append, hp s]
    exact hn.2 s

end Schedule
end PathPrinting.Bits
