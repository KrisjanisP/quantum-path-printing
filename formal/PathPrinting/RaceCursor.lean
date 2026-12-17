module

public import PathPrinting.RaceFlat
public import PathPrinting.TypedFetch

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Race
open Spool Ten

variable {V I : Type} [DecidableEq V] {n d j : ℕ} {G D : SimpleGraph V}
  {a f : Fetch V I} {P : Inventory}

/-- The path and the subgraph are indices or proofs. Only the single
array of headers and occupied frames is stored. -/
structure Cursor (G : SimpleGraph V) (a : Fetch V I) (n d j : ℕ)
    (D : SimpleGraph V) (f : Fetch V I) where
  memory : Strip V I n d
  path : Trail G a n d j D f (expand memory)

namespace Cursor

def ofTrail {l : List (Shelf V I n d)} (t : Trail G a n d j D f l) : Cursor G a n d j D f :=
  ⟨compress l,by rw [t.expand_compress]; exact t⟩

def root (G : SimpleGraph V) (a : Fetch V I) (n d : ℕ) : Cursor G a n d d G a :=
  ofTrail .root

/-- Rebuild cuts with the actual two endpoints on each saved tag,
even when the two candidates in a duel refer to the same edge. -/
def gather (G : SimpleGraph V) (a : Fetch V I) :
    (l : List (Shelf V I n d)) → Cuts G (recover G a l).1
  | [] => Cuts.root G
  | u::l => ((gather G a l).stack (frames u)).deletePair (endpoints (duelData u))

theorem gather_length (l : List (Shelf V I n d)) :
    (gather G a l).edges.length = expense l := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    simp only [gather,Cuts.deletePair,List.length_cons,Cuts.stack_length,ih]
    simp only [expense,List.map_cons,List.sum_cons]
    omega

def route (G : SimpleGraph V) (wire : Channel P a) :
    (l : List (Shelf V I n d)) → Channel P (recover G a l).2
  | [] => wire
  | u::l => ((route G wire l).stack (frames u)).delete (dropEdge (duelData u))

variable (c : Cursor G a n d j D f)

def cuts : Cuts G D where
  edges := (gather G a (expand c.memory)).edges
  spec := by
    intro x y
    have h := congrArg (fun r => r.1.Adj x y) c.path.recover_eq
    exact (iff_of_eq h.symm).trans ((gather G a (expand c.memory)).spec x y)

theorem space : c.cuts.edges.length + j = d := by
  change (gather G a (expand c.memory)).edges.length + j = d
  rw [gather_length]
  exact c.path.depth.2.1

def channel (wire : Channel P a) : Channel P f :=
  let r := route G wire (expand c.memory)
  ⟨r.base,r.issue,r.post,fun x i =>
    (r.agree x i).trans (congrArg (fun q => q.2 x i) c.path.recover_eq)⟩

def grant : Coupons n :=
  ((expand c.memory).head?.map fun u => u.2.2.2.2.1.2.2.2.2).getD (fun _ => 0)

variable (s : State V I j) (hs : s.stack.length < j) (i : Fin (Script.fuel j+2))
  (b : Verifier.Bank V n) (p : Panel n) (z : Pair (graph D s.stack) I) (phase : Option (Stub n))

include c in
theorem fits : j ≤ d := by have := c.space; omega

def push : Cursor G a n d (j-(s.stack.length+1))
    ((graph D s.stack).deleteEdges {(edge z phase).val})
    (Runner.remove (access f s.stack) (edge z phase).val) :=
  ofTrail (c.path.enter c.fits s hs i b p z phase)

include hs in
theorem push_read :
    expand (c.push s hs i b p z phase).memory =
      shelve c.fits s i b p z phase :: expand c.memory :=
  (c.path.enter c.fits s hs i b p z phase).expand_compress

include hs in
theorem push_grant : (c.push s hs i b p z phase).grant = p.2.2.2.2 := by
  rw [grant,push_read]
  rfl

include hs in
theorem push_pop :
    let m := (c.push s hs i b p z phase).memory
    let l := expand m
    l.head? = some (shelve c.fits s i b p z phase) ∧
      l.tail = expand c.memory ∧ recover G a l.tail = (D,f) := by
  dsimp only
  rw [push_read]
  exact ⟨rfl,rfl,c.path.recover_eq⟩

end Cursor
end PathPrinting.Electrical.Race
