module

public import PathPrinting.SingleRetry
public import PathPrinting.SingleLadder

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Search

open Dialogue
variable {V : Type} [Fintype V] {G : SimpleGraph V} (Q : Search G) (n k : ℕ)
  (i : Q.Clock) (f : Fin (rounds V)) (x y : V)

def splitScan : Q.Scan n k (Option (V × V)) :=
  (Q.climb n k i f x y).bind fun j => Q.retryScan n k i f j x y 0 k

def splitPart (a : Q.Address n k) : Prop :=
  Q.area n k (some (f,.inl 2)) a ∨ Q.retryPart n k f 0 a

theorem split_block :
    (Q.splitScan n k i f x y).Block (Q.splitPart n k f) (Q.splitCost n k i) := by
  rw [splitScan,splitCost]
  apply (Q.climb_block n k i f x y).bind (T := Q.retryPart n k f 0)
  · exact fun j => Q.retry_block n k i f j x y 0 k
  · exact fun _ => Or.inl
  · exact fun _ => Or.inr
  · rintro a ha ⟨t,_,ht⟩
    have := ha.symm.trans ht
    cases this

theorem split_eval (w : Q.Observations k × Q.Samples) :
    (Q.splitScan n k i f x y).eval w = Q.trySplit w.1 w.2 i f.val x y := by
  rw [splitScan,eval_bind,climb_eval,retry_eval _ _ _ _ _ _ _ _ _ _ (by omega)]
  simp only [trySplit,dite_eq_left f.isLt,Fin.eta,Nat.zero_add]

/-- `none` is failure, `true` emits the edge and `false` changes the
two live endpoints for the next round. -/
abbrev MovePair (V : Type) := Option (Bool × V × V)

def decideSplit (uv : Option (V × V)) : Q.Scan n k (MovePair V) :=
  match uv with
  | none => .stop none
  | some (u,v) =>
    (Q.queryHit n k i f true x u).bind fun l =>
      if l then .stop (some (false,x,u))
      else if Q.P s(u,v) then .stop (some (true,u,v))
      else .stop (some (false,v,y))

def roundScan : Q.Scan n k (MovePair V) :=
  (Q.queryHit n k i f false x y).bind fun b =>
    if b then (Q.splitScan n k i f x y).bind (Q.decideSplit n k i f x y) else .stop none

def roundPart (a : Q.Address n k) : Prop :=
  ∃ b, Q.area n k (some (f,b)) a

def roundCost := 2*(n*Q.rate i) + Q.splitCost n k i

theorem decide_block (uv : Option (V × V)) :
    (Q.decideSplit n k i f x y uv).Block (Q.area n k (some (f,.inl 1))) (n*Q.rate i) := by
  rcases uv with _|⟨u,v⟩
  · exact .stop _ _ _
  rw [decideSplit]
  apply (Q.hit_block n k i f true x u).bind (T := fun _ => False) (c := 0)
  · intro l
    split
    · exact .stop _ _ _
    split <;> exact .stop _ _ _
  · exact fun _ h => h
  · exact fun _ h => h.elim
  · exact fun _ _ h => h

theorem round_block :
    (Q.roundScan n k i f x y).Block (Q.roundPart n k f) (Q.roundCost n k i) := by
  let R := Q.area n k (some (f,.inl 1))
  let T := fun a => Q.splitPart n k f a ∨ R a
  rw [roundScan,roundCost,show 2*(n*Q.rate i) + Q.splitCost n k i =
    n*Q.rate i + (Q.splitCost n k i + n*Q.rate i) by omega]
  apply (Q.hit_block n k i f false x y).bind (T := T)
  · intro b
    split
    · apply (Q.split_block n k i f x y).bind (T := R)
      · exact fun uv => Q.decide_block n k i f x y uv
      · exact fun _ => Or.inl
      · exact fun _ => Or.inr
      · rintro a (h | ⟨t,_,h⟩) h' <;>
          have he := h.symm.trans h' <;> simp at he
    · exact .stop _ _ _
  · exact fun _ h => ⟨_,h⟩
  · rintro _ ((h | ⟨t,_,h⟩) | h) <;> exact ⟨_,h⟩
  · rintro _ h ((h' | ⟨t,_,h'⟩) | h') <;>
      have he := h.symm.trans h' <;> simp at he

end PathPrinting.Forest.Search
