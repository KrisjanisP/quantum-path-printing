module

public import PathPrinting.ContestRead

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph

theorem Spells.lift_delete {V I : Type} [DecidableEq V] {D : SimpleGraph V}
    {read : Fetch V I} {e : Sym2 V} {x y : V}
    {q : (D.deleteEdges {e}).Walk x y} {l : List (Arrow V I)}
    (h : Spells (Runner.remove read e) q l) :
    Spells read (q.mapLe (D.deleteEdges_le _)) l := by
  induction h with
  | nil => exact .nil _
  | cons hr hs ih =>
    apply Spells.cons _ ih
    cases he : read _ _ with
    | none => simp [Runner.remove, filteredFetch, he] at hr
    | some v =>
      simp only [Runner.remove, filteredFetch, he, Option.bind_some] at hr
      split at hr
      · cases Option.some.inj hr
        rfl
      · contradiction

theorem Spells.append {V I : Type} {D : SimpleGraph V} {read : Fetch V I}
    {x y z : V} {p : D.Walk x y} {q : D.Walk y z}
    {l r : List (Arrow V I)} (hl : Spells read p l) (hr : Spells read q r) :
    Spells read (p.append q) (l ++ r) := by
  induction hl with
  | nil => simpa using hr
  | cons h _ ih => simpa using Spells.cons h (ih hr)

def joined {V I : Type} (a : Arrow V I) (l r : Bool × List (Arrow V I)) :=
  (l.1 && r.1, l.2 ++ a :: r.2)

theorem Delivered.join {V I : Type} [DecidableEq V] {D : SimpleGraph V}
    {read : Fetch V I} {x y u v : V} {i : I} {l r : Bool × List (Arrow V I)}
    {d m n : ℕ} (adj : D.Adj u v) (hi : read u i = some v)
    (hd : m+1+n = d)
    (hl : Delivered (D.deleteEdges {s(u,v)}) (Runner.remove read s(u,v)) x u m l)
    (hr : Delivered (D.deleteEdges {s(u,v)}) (Runner.remove read s(u,v)) v y n r) :
    Delivered D read x y d (joined ⟨u,i,v⟩ l r) := by
  obtain ⟨bl, p, hp, sp⟩ := hl
  obtain ⟨br, q, hq, sq⟩ := hr
  refine ⟨by simp [joined, bl, br], (p.mapLe (D.deleteEdges_le _)).append
    (.cons adj (q.mapLe (D.deleteEdges_le _))), ?_, ?_⟩
  · simp only [Walk.length_append, Walk.length_cons, Walk.length_mapLe, hp, hq]
    omega
  · exact sp.lift_delete.append (.cons hi sq.lift_delete)

end PathPrinting.Electrical
