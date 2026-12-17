module

public import PathPrinting.RaceFrame

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Race
open Balls.Table Spool

variable {V I : Type} [DecidableEq V] {n d j : ℕ} {G D : SimpleGraph V} {a f : Fetch V I}
  {l : List (Shelf V I n d)}

/-- Top first. Ordinary descent contributes its pending writer frames;
each dry descent consumes one additional unit. No graph or fetch is
stored in the list. -/
inductive Trail (G : SimpleGraph V) (a : Fetch V I) (n d : ℕ) :
    ℕ → SimpleGraph V → Fetch V I → List (Shelf V I n d) → Prop
  | root : Trail G a n d d G a []
  | enter {j E r l} (t : Trail G a n d j E r l)
      (hj : j ≤ d) (s : State V I j) (hs : s.stack.length < j)
      (i : Fin (Script.fuel j+2)) (b : Verifier.Bank V n) (p : Panel n)
      (z : Pair (graph E s.stack) I) (phase : Option (Stub n)) :
      Trail G a n d (j-(s.stack.length+1))
        ((graph E s.stack).deleteEdges {(edge z phase).val})
        (Runner.remove (access r s.stack) (edge z phase).val)
        (shelve hj s i b p z phase :: l)

def recover (G : SimpleGraph V) (a : Fetch V I) :
    List (Shelf V I n d) → SimpleGraph V × Fetch V I
  | [] => (G,a)
  | u::l =>
    let c := recover G a l
    let k := dropEdge (duelData u)
    ((graph c.1 (frames u)).deleteEdges {k},Runner.remove (access c.2 (frames u)) k)

def expense (l : List (Shelf V I n d)) := (l.map (fun u => (frames u).length+1)).sum

theorem Trail.recover_eq (h : Trail G a n d j D f l) : recover G a l = (D,f) := by
  induction h with
  | root => rfl
  | enter _ hj s _ i b p z phase ih =>
    rw [recover,ih,frames_shelve,show duelData (shelve hj s i b p z phase) = tags z phase
      from rfl,drop_tags]

theorem Trail.depth (h : Trail G a n d j D f l) :
    l.length ≤ expense l ∧ expense l + j = d ∧ ∃ c : Cuts G D, c.edges.length = expense l := by
  induction h with
  | root => exact ⟨le_rfl,by simp [expense],Cuts.root G,rfl⟩
  | enter _ hj s hs i b p z phase ih =>
    obtain ⟨hl,hd,c,hc⟩ := ih
    simp only [expense,List.map_cons,List.sum_cons,frames_shelve,List.length_cons] at *
    refine ⟨by omega,by omega,(c.stack s.stack).delete (edge z phase).val,?_⟩
    rw [Cuts.delete_length,Cuts.stack_length,hc]
    omega

def load (l : List (Shelf V I n d)) : Rack V I n d := packList d id l
def unload (m : Rack V I n d) := readList id m

theorem Trail.unload_load (h : Trail G a n d j D f l) : unload (load l) = l := by
  obtain ⟨hl,hd,_⟩ := h.depth
  exact readList_pack (by omega) (fun _ _ => rfl)

theorem Trail.resume (h : Trail G a n d j D f l) :
    recover G a (unload (load l)) = (D,f) ∧
      ∃ c : Cuts G D, c.edges.length + j = d := by
  rw [h.unload_load,h.recover_eq]
  obtain ⟨_,hd,c,hc⟩ := h.depth
  exact ⟨rfl,c,by rw [hc,hd]⟩

theorem Trail.pop {u : Shelf V I n d} (h : Trail G a n d j D f (u::l)) :
    (load (u::l)) ⟨0,by have := h.depth; simp only [List.length_cons] at this; omega⟩ = some u ∧
    load (unload (load (u::l))).tail = load l ∧
    ∃ k E r, Trail G a n d k E r l ∧ j < k := by
  rw [h.unload_load]
  refine ⟨rfl,rfl,?_⟩
  cases h with
  | enter t _ _ hs => exact ⟨_,_,_,t,by omega⟩

end PathPrinting.Electrical.Race
