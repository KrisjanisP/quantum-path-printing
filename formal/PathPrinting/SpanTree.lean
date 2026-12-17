module

public import PathPrinting.RailForest
public import PathPrinting.RailPath

@[expose] public section
namespace PathPrinting.Hidden.Span
open Rail Parity

variable {r u n : ℕ}

/-- Two heaps, an extension at the left root, and isolated padding. -/
abbrev Point (r u n : ℕ) := (Bool × Fin (4*r)) ⊕ Fin u ⊕ Fin (n-(8*r+u))

def hub (s : Bool) (v : Fin (4*r)) : Point r u n := .inl (s,v)

def root (hr : 0 < r) (s : Bool) : Point r u n := hub s ⟨1,by omega⟩

def tail (j : Fin u) : Point r u n := .inr (.inl j)

abbrev Pair (r : ℕ) := Row r × Row r

inductive Link (x : Pair r) : Point r u n → Point r u n → Prop where
  | fork (s : Bool) (i j : Fin (4*r)) (hj : 2 ≤ j.val) (he : j.val/2 = i.val) :
      Link x (hub s i) (hub s j)
  | bridge : Link x (hub false (leaf x.1)) (hub true (leaf x.2))
  | base (hr : 0 < r) (hu : 0 < u) : Link x (root hr false) (tail ⟨0,hu⟩)
  | step (i j : Fin u) (he : j.val = i.val+1) : Link x (tail i) (tail j)

theorem Link.ne {x : Pair r} {v w : Point r u n} (h : Link x v w) : v ≠ w := by
  cases h with
  | fork s i j hj he =>
    intro h
    have := congrArg Fin.val (Prod.mk.inj (Sum.inl.inj h)).2
    omega
  | bridge => simp [hub]
  | base => simp [root, hub, tail]
  | step i j he => simp [tail, Fin.ext_iff]; omega

def graph (x : Pair r) : SimpleGraph (Point r u n) where
  Adj v w := Link x v w ∨ Link x w v
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => (h.elim id id).ne rfl⟩

theorem adj {x : Pair r} {v w : Point r u n} :
    (graph x).Adj v w ↔ Link x v w ∨ Link x w v := Iff.rfl

end PathPrinting.Hidden.Span
