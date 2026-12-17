module

public import PathPrinting.ArborPopulate

@[expose] public section
namespace PathPrinting.Physical.Reciprocal

variable {n u p : ℕ}

abbrev ScanGate (u p : ℕ) := PopGate u p ⊕ JoinGate u p

def scanAct (w : Word (1+u)) (y : Fin (2^p) → Word (1+u)) :
    ScanGate u p → JoinLabel u p → JoinLabel u p
  | .inl g, z => (popAct w y g z.1,z.2)
  | .inr g, z => joinAct g z

def scanRun (w : Word (1+u)) (y : Fin (2^p) → Word (1+u)) (c : List (ScanGate u p))
    (z : JoinLabel u p) := c.foldl (fun t g => scanAct w y g t) z

private theorem scan_append (w : Word (1+u)) (y : Fin (2^p) → Word (1+u))
    (c d : List (ScanGate u p)) (z : JoinLabel u p) :
    scanRun w y (c++d) z = scanRun w y d (scanRun w y c z) := List.foldl_append

theorem scan_undo (w : Word (1+u)) (y : Fin (2^p) → Word (1+u))
    (c : List (ScanGate u p)) (z : JoinLabel u p) :
    scanRun w y c.reverse (scanRun w y c z) = z := by
  induction c generalizing z with
  | nil => rfl
  | cons g c ih =>
    rw [List.reverse_cons,scan_append]
    refine (congrArg (scanAct w y g) (ih (scanAct w y g z))).trans ?_
    rcases g with g | g | g
    · exact Prod.ext (pop_undo w y [g] z.1) rfl
    · exact Prod.ext (involutive g z.1) rfl
    · exact priorityRun_reverse [g] z

def scanPerm (w : Word (1+u)) (y : Fin (2^p) → Word (1+u))
    (c : List (ScanGate u p)) : Equiv.Perm (JoinLabel u p) where
  toFun := scanRun w y c
  invFun := scanRun w y c.reverse
  left_inv := scan_undo w y c
  right_inv z := by simpa using scan_undo w y c.reverse z

private theorem scan_pop (w : Word (1+u)) (y : Fin (2^p) → Word (1+u))
    (c : List (PopGate u p)) (z : JoinLabel u p) :
    scanRun w y (c.map Sum.inl) z = (popRun w y c z.1,z.2) := by
  induction c generalizing z with
  | nil => rfl
  | cons g c ih => exact ih (popAct w y g z.1,z.2)

private theorem scan_join (w : Word (1+u)) (y : Fin (2^p) → Word (1+u))
    (c : List (JoinGate u p)) (z : JoinLabel u p) :
    scanRun w y (c.map Sum.inr) z = joinRun c z := by
  induction c generalizing z with
  | nil => rfl
  | cons g c ih => exact ih (joinAct g z)

def scanCode (u p : ℕ) : List (ScanGate u p) :=
  (popCode u p).map Sum.inl ++ (joinCode u p).map Sum.inr ++
    (popCode u p).reverse.map Sum.inl

def empty (u : ℕ) (t : Priority.Target p) : JoinLabel u p :=
  (emptyRows u p,t,zero (2^p+1))

/-- Load the request and all reply rows, XOR the earliest return port,
and erase rows, mask and carries. The target need not be zero. -/
theorem scan_run (h : n ≤ 2^u) (x : Fin n) (y : Fin (2^p) → Word (1+u))
    (t : Priority.Target p) :
    scanRun (flagged (indexLabel h) (some x)) y (scanCode u p) (empty u t) =
      empty u (xorWord t (flagged (digits p)
        ((List.finRange (2^p)).find? (fun i => readFlag h (y i) = some x)))) := by
  have undo := pop_undo (flagged (indexLabel h) (some x)) y (popCode u p) (emptyRows u p)
  rw [pop_setup] at undo
  simp only [scanCode,scan_append,scan_pop,scan_join,empty,pop_setup,join_run,undo]

theorem scan_length (u p : ℕ) : (scanCode u p).length = 2^p*(8*u+p+15) := by
  simp only [scanCode,List.length_append,List.length_reverse,List.length_map,pop_length,join_length]
  ring

end PathPrinting.Physical.Reciprocal
