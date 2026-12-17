module

public import PathPrinting.VerifierState

@[expose] public section
namespace PathPrinting.Electrical
open SimpleGraph

variable {V I : Type} {D : SimpleGraph V} {x y : V} {read : Fetch V I}
  {p : D.Walk x y} {l : List (Arrow V I)}

/-- The slots in the actual emission sequence describe this walk.
This relation is proof data, never an input to a verifier. -/
inductive Spells (read : Fetch V I) {D : SimpleGraph V} :
    {x y : V} → D.Walk x y → List (Arrow V I) → Prop
  | nil (x : V) : Spells read (Walk.nil (u := x)) []
  | cons {x y z : V} {p : D.Walk y z} {l : List (Arrow V I)}
      {h : D.Adj x y} {i : I} (hr : read x i = some y) (hs : Spells read p l) :
      Spells read (.cons h p) (⟨x,i,y⟩::l)

theorem Represents.spells (h : Represents D read) (p : D.Walk x y) :
    ∃ l, Spells read p l := by
  induction p with
  | nil => exact ⟨[],.nil _⟩
  | cons a _ ih =>
    obtain ⟨l,hl⟩ := ih
    obtain ⟨i,hi⟩ := (h _ _).mp a
    exact ⟨_,.cons hi hl⟩

theorem Spells.length (h : Spells read p l) : l.length = p.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

open Verifier
variable [DecidableEq V]

theorem Spells.fold (h : Spells read p l) (e f : Sym2 V) (r : Slip) {n : ℕ}
    (hn : r.len+p.length ≤ n) :
    ∃ t, l.foldl (feed read e f n) (some (x,r)) = some (y,t) ∧ t.len = r.len+p.length := by
  induction h generalizing r with
  | nil => exact ⟨r,rfl,rfl⟩
  | @cons u v w q l h i hr _ ih =>
    rw [Walk.length_cons] at hn
    have hlt : r.len < n := by omega
    simp only [List.foldl_cons,feed,hlt,hr, and_self,↓reduceIte]
    obtain ⟨t,ht,hlen⟩ := ih
      ⟨r.len+1,r.left || decide (e = s(u,v)),r.right || decide (f = s(u,v))⟩
      (by dsimp; omega)
    exact ⟨t,ht,by dsimp at hlen; rw [Walk.length_cons]; omega⟩

theorem Spells.complete (h : Spells read p l) (e f : Sym2 V) {n : ℕ} (hn : p.length ≤ n) :
    ∃ t, finish y (l.foldl (feed read e f n) (start x)) = some t ∧ t.len = p.length := by
  obtain ⟨t,ht,hl⟩ := h.fold e f ⟨0,false,false⟩ (by simpa using hn)
  exact ⟨t,by simp [start,ht,finish],by simpa using hl⟩

end PathPrinting.Electrical
