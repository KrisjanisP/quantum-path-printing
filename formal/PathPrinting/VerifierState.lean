module

public import PathPrinting.ContestArrow
public import PathPrinting.ContestSlip

@[expose] public section
namespace PathPrinting.Electrical.Verifier
open SimpleGraph

variable {V I : Type} [DecidableEq V] {D : SimpleGraph V} {x y : V}
  {read : Fetch V I} {e f : D.edgeSet} {n : ℕ}

/-- `none` is a permanently failed verification. The stream excludes
the initial vertex, so the first reported source must agree with x. -/
abbrev State (V : Type) := Option (V × Slip)

def start (x : V) : State V := some (x,⟨0,false,false⟩)

def feed (read : Fetch V I) (e f : Sym2 V) (n : ℕ) :
    State V → Arrow V I → State V
  | none, _ => none
  | some (u,r), a =>
      if r.len < n ∧ u = a.src ∧ read a.src a.slot = some a.dst then
        some (a.dst,⟨r.len+1,r.left || decide (e = s(a.src,a.dst)),
          r.right || decide (f = s(a.src,a.dst))⟩)
      else none

def finish (y : V) : State V → Option Slip
  | none => none
  | some (v,r) => if v = y then some r else none

def Valid (D : SimpleGraph V) (x : V) (e f : D.edgeSet) (n : ℕ) (s : State V) :=
  ∀ y r, s = some (y,r) → r.len ≤ n ∧ ValidSlip D x y e f r

omit [DecidableEq V] in
theorem valid_start (D : SimpleGraph V) (x : V) (e f : D.edgeSet) (n : ℕ) :
    Valid D x e f n (start x) := by
  intro y r h
  cases h
  exact ⟨Nat.zero_le _,.nil,rfl,by simp,by simp⟩

/-- The slot lookup can be in a strictly smaller filter than the graph
in which the two contenders are being compared. -/
theorem Valid.feed {s : State V} (h : Valid D x e f n s)
    (hr : ∀ u i v, read u i = some v → D.Adj u v) (a : Arrow V I) :
    Valid D x e f n (Verifier.feed read e.val f.val n s a) := by
  intro v t ht
  cases s with
  | none => contradiction
  | some z =>
    rcases z with ⟨u,r⟩
    obtain ⟨_,q,hq,hl,hr'⟩ := h u r rfl
    rw [Verifier.feed] at ht
    split at ht
    · rename_i hpass
      obtain ⟨hn,rfl,ha⟩ := hpass
      cases ht
      have adj := hr _ _ _ ha
      refine ⟨hn,q.append adj.toWalk,by simp [hq],?_,?_⟩
      · simp [hl]
      · simp [hr']
    · contradiction

theorem Valid.fold {s : State V} (h : Valid D x e f n s)
    (hr : ∀ u i v, read u i = some v → D.Adj u v) (l : List (Arrow V I)) :
    Valid D x e f n (l.foldl (Verifier.feed read e.val f.val n) s) := by
  induction l generalizing s with
  | nil => exact h
  | cons a _ ih => exact ih (h.feed hr a)

theorem Valid.finish {s : State V} (h : Valid D x e f n s) {r : Slip}
    (he : Verifier.finish y s = some r) : r.len ≤ n ∧ ValidSlip D x y e f r := by
  cases s with
  | none => contradiction
  | some z =>
    rcases z with ⟨v,t⟩
    rw [Verifier.finish] at he
    split at he
    · rename_i hv
      subst v
      cases he
      exact h _ _ rfl
    · contradiction

end PathPrinting.Electrical.Verifier
