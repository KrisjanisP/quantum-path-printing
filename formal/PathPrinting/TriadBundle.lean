module

public import PathPrinting.TriadEval
public import PathPrinting.HashNumeral

@[expose] public section
namespace PathPrinting.Blocks.Triad

/-- Two shared field banks, one zero-multiplier line, the d signs,
a zero-test line for those signs and a single target. -/
abbrev Bundle (k e d : ℕ) :=
  Vector k × Vector k × Line e × Hash.Bits d × Line d × B

inductive Pin (k e d : ℕ)
  | query (j : Fin d) (g : Gate k e)
  | test (g : Gate k d)

abbrev Script (k e d : ℕ) := List (Pin k e d)

variable {k e d : ℕ}

def insert (s : Hash.Bits d) (j : Fin d) (l : Line d) (t : B) :
    State k e → Bundle k e d
  | (x,y,w,b) => (x,y,w,Function.update s j b,l,t)

def keep (w : Line e) (s : Hash.Bits d) : State k d → Bundle k e d
  | (x,y,l,t) => (x,y,w,s,l,t)

/-- The j-th sign is the output wire while running its own circuit.
During the final test, `numeral_testBit` identifies each address tap
with the corresponding sign wire. -/
def Pin.act (p : Fin d → Addr e) : Pin k e d → Bundle k e d → Bundle k e d
  | .query j g, (x,y,w,s,l,t) => insert s j l t (g.act (p j) (x,y,w,s j))
  | .test g, (x,y,w,s,l,t) => keep w s (g.act (Hash.numeral d s) (x,y,l,t))

theorem on_insert (p : Fin d → Addr e) (j : Fin d) (g : Gate k e)
    (s : Hash.Bits d) (l : Line d) (t : B) (a : State k e) :
    (Pin.query j g).act p (insert s j l t a) = insert s j l t (g.act (p j) a) := by
  rcases a with ⟨x,y,w,b⟩
  simp only [Pin.act,insert,Function.update_self]
  generalize Gate.act _ _ _ = v
  rcases v with ⟨x',y',w',b'⟩
  simp only [Function.update_idem]

theorem on_keep (p : Fin d → Addr e) (g : Gate k d) (w : Line e)
    (s : Hash.Bits d) (a : State k d) :
    (Pin.test g).act p (keep w s a) = keep w s (g.act (Hash.numeral d s) a) := by
  rcases a with ⟨x,y,l,t⟩
  rfl

theorem Pin.involutive (g : Pin k e d) (p : Fin d → Addr e) : Function.Involutive (g.act p) := by
  rintro ⟨x,y,w,s,l,t⟩
  cases g with
  | query j g =>
    change (Pin.query j g).act p (insert s j l t (g.act (p j) (x,y,w,s j))) = _
    rw [on_insert,g.involutive,insert,Function.update_eq_self]
  | test g =>
    change (Pin.test g).act p (keep w s (g.act (Hash.numeral d s) (x,y,l,t))) = _
    rw [on_keep,g.involutive]
    rfl

def execute (l : Script k e d) (p : Fin d → Addr e) (a : Bundle k e d) :=
  l.foldl (fun w g => g.act p w) a

theorem execute_append (l r : Script k e d) (p : Fin d → Addr e) (s : Bundle k e d) :
    execute (l++r) p s = execute r p (execute l p s) := List.foldl_append

theorem reverse (l : Script k e d) (p : Fin d → Addr e) (s : Bundle k e d) :
    execute l.reverse p (execute l p s) = s := by
  induction l generalizing s with
  | nil => rfl
  | cons g l ih =>
    rw [List.reverse_cons,execute_append]
    change (g.act p) (execute l.reverse p (execute l p (g.act p s))) = s
    rw [ih]
    exact g.involutive p s

theorem query_run (q : Circuit k e) (p : Fin d → Addr e) (j : Fin d)
    (s : Hash.Bits d) (l : Line d) (t : B) (a : State k e) :
    execute (q.map (Pin.query j)) p (insert s j l t a) = insert s j l t (run q (p j) a) := by
  induction q generalizing a with
  | nil => rfl
  | cons g q ih =>
    change execute (q.map (Pin.query j)) p ((Pin.query j g).act p _) = _
    rw [on_insert,ih]
    rfl

theorem test_run (q : Circuit k d) (p : Fin d → Addr e)
    (w : Line e) (s : Hash.Bits d) (a : State k d) :
    execute (q.map Pin.test) p (keep w s a) = keep w s (run q (Hash.numeral d s) a) := by
  induction q generalizing a with
  | nil => rfl
  | cons g q ih =>
    change execute (q.map Pin.test) p ((Pin.test g).act p _) = _
    rw [on_keep,ih]
    rfl

end PathPrinting.Blocks.Triad
