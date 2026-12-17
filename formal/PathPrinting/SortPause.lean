module

public import PathPrinting.SortSweep

@[expose] public section
namespace PathPrinting.Electrical.Board.Slide
variable {n : ℕ}

/-- Insertion index, unvisited length, displaced cell and row comparisons. -/
abbrev Hand (n : ℕ) := Fin (n+1) × Fin (n+1) × Cell n × Fin (n+1)

/-- Unprocessed input length, table and totals, optional active sweep. -/
abbrev Cursor (n : ℕ) := Fin (n+1) × Register n × Option (Hand n)

def steps (n : ℕ) := n*(n+2)

/-- Include the other buffer on a copy and the padded-loop countdown. -/
abbrev Pause (n : ℕ) := Cursor n × Buffer n × Fin (steps n+1)

def start (n : ℕ) : Cursor n :=
  (Fin.last n,(Vector.replicate n none,0,0),none)

end PathPrinting.Electrical.Board.Slide
