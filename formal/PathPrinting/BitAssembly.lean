module

public import PathPrinting.BitPadded

@[expose] public section
namespace PathPrinting.Bits

variable {d w : ℕ}

def Program.assemble : Program d w → Block d w
  | [] => ⟨fun _ => [], id⟩
  | l :: p =>
    let tail := Program.assemble p
    ⟨fun b => l.issue b ++ tail.code (!b), fun b => tail.out (!b)⟩

theorem Program.assemble_cost (p : Program d w) (a : Deck d w) :
    p.assemble.cost a = p.length * (d*w) := by
  induction p generalizing a with
  | nil => simp [Program.assemble, Block.cost]
  | cons l p ih =>
    change (l.issue a.1 ++ (Program.assemble p).code (!a.1)).length = (p.length + 1) * (d*w)
    have h := ih (!a.1, a.2)
    change ((Program.assemble p).code (!a.1)).length = _ at h
    simp [Line.issue_length, h, Nat.add_mul, Nat.add_comm]

theorem Program.assemble_live (p : Program d w) (a : Deck d w) :
    live (p.assemble.fire a) = p.run (live a) := by
  induction p generalizing a with
  | nil => rfl
  | cons l p ih =>
    change Code.run (l.issue a.1 ++ (Program.assemble p).code (!a.1)) a.2
      ((Program.assemble p).out (!a.1)) = Program.run p (l.eval (live a))
    rw [Code.run, List.foldl_append]
    change live ((Program.assemble p).fire (!a.1, Code.run (l.issue a.1) a.2)) = _
    rw [ih, show live (!a.1, Code.run (l.issue a.1) a.2) = l.eval (live a) from
      l.issue_run a.1 a.2]

theorem Program.run_append (p q : Program d w) (b : Buffer d w) :
    Program.run (p ++ q) b = q.run (p.run b) := by
  simp only [Program.run, List.foldl_append]

def Program.pad (p : Program d w) (n : ℕ) : Program d w :=
  p ++ List.replicate (n - p.length) identityLine

theorem Program.pad_length (p : Program d w) {n : ℕ} (h : p.length ≤ n) :
    (p.pad n).length = n := by
  simp [Program.pad, Nat.add_sub_of_le h]

theorem Program.pad_run (p : Program d w) (n : ℕ) (b : Buffer d w) :
    (p.pad n).run b = p.run b := by
  rw [Program.pad, Program.run_append]
  exact replicate_identity _ _

theorem Net.exact_block {S : Type} {d w t : ℕ} {A B : Bank S w}
    (h : Net d t A B) :
    ∃ q : Block d w, (∀ a, q.cost a = t*(d*w)) ∧
      ∀ (s : S) (a : Deck d w), live a = encode d A s →
        live (q.fire a) = encode d B s := by
  obtain ⟨p,hp,hc⟩ := h.compile
  refine ⟨(p.pad t).assemble,fun a => ?_,fun s a ha => ?_⟩
  · rw [Program.assemble_cost,p.pad_length hp]
  · rw [Program.assemble_live,ha,p.pad_run,hc]

end PathPrinting.Bits
