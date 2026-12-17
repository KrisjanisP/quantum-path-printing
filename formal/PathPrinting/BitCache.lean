module

public import PathPrinting.BitPadded

@[expose] public section
namespace PathPrinting.Bits

variable {d w : ℕ}

abbrev Table (d w : ℕ) := Vector (Vector Bool w) d
abbrev Cache (d w : ℕ) := Table d w × Table d w

def materialize (b : Buffer d w) : Table d w :=
  Vector.ofFn fun j => Vector.ofFn fun i => b (j, i)

def lookup (t : Table d w) : Buffer d w :=
  fun p => t[p.1][p.2]

def select (m : Cache d w) (b : Bool) : Table d w :=
  if b then m.2 else m.1

def observe (m : Cache d w) : Duo d w :=
  fun b => lookup (select m b)

def store (t : Table d w) (p : Pos d w) (v : Bool) : Table d w :=
  t.set p.1 ((t[p.1]).set p.2 v)

def step (i : Write d w) (m : Cache d w) : Cache d w :=
  let v := i.c.eval (lookup (select m i.src))
  if i.src then (store m.1 i.dst v, m.2)
  else (m.1, store m.2 i.dst v)

private theorem lookup_materialize (b : Buffer d w) : lookup (materialize b) = b := by
  funext p
  cases p
  simp [lookup, materialize]

private theorem lookup_store (t : Table d w) (p q : Pos d w) (v : Bool) :
    lookup (store t p v) q = if q = p then v else lookup t q := by
  rcases p with ⟨j, i⟩
  rcases q with ⟨k, h⟩
  by_cases e : k = j
  · subst k
    by_cases f : h = i
    · subst h
      simp [lookup, store]
    · have hf : h.val ≠ i.val := fun h' => f (Fin.ext h')
      simp [lookup, store, f, Ne.symm hf]
  · have he : j.val ≠ k.val := fun h' => e (Fin.ext h'.symm)
    simp [lookup, store, e, he]

private theorem observe_step (i : Write d w) (m : Cache d w) :
    observe (step i m) = i.eval (observe m) := by
  funext b p
  cases i with
  | mk src dst c =>
    cases src <;> cases b <;>
      simp [step, observe, select, Write.eval, lookup_store]

def runCache (p : Code d w) (m : Cache d w) : Cache d w :=
  p.foldl (fun x i => step i x) m

private theorem observe_run (p : Code d w) (m : Cache d w) :
    observe (runCache p m) = p.run (observe m) := by
  induction p generalizing m with
  | nil => rfl
  | cons i p ih =>
    change observe (runCache p (step i m)) = Code.run p (i.eval (observe m))
    rw [ih, observe_step]

def Block.fast (q : Block d w) (a : Deck d w) : Deck d w :=
  (q.out a.1, observe (runCache (q.code a.1)
    (materialize (a.2 false), materialize (a.2 true))))

theorem Block.fast_eq (q : Block d w) (a : Deck d w) : q.fast a = q.fire a := by
  simp only [Block.fast, Block.fire, observe_run]
  congr 1
  congr 1
  funext b
  cases b <;> simp [observe, select, lookup_materialize]

end PathPrinting.Bits
