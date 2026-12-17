module

public import PathPrinting.BallStream

@[expose] public section
noncomputable section
namespace PathPrinting.Balls.Stream

open Paid

variable {V : Type}

/-- Pending call depths increase strictly from left to right. -/
inductive Tail : ℕ → ℕ → Stack V → Prop
  | nil {lo hi} : Tail lo hi []
  | cons {lo hi k x y rest} : lo ≤ k → k ≤ hi → Tail (k+1) hi rest →
      Tail lo hi (.call k x y :: rest)

theorem Tail.lower {lo lo' hi : ℕ} {rest : Stack V}
    (h : Tail lo hi rest) (hle : lo' ≤ lo) : Tail lo' hi rest := by
  cases h with
  | nil => exact .nil
  | cons h1 h2 h3 => exact .cons (by omega) h2 h3

theorem Tail.length_le {lo hi : ℕ} {rest : Stack V} (h : Tail lo hi rest) :
    rest.length ≤ hi + 1 - lo := by
  induction h with
  | nil => simp
  | cons h1 h2 h3 ih => simp only [List.length_cons]; omega

def Plan (m R : ℕ) (stack : Stack V) : Prop :=
  (∃ (l : List V) (rest : Stack V), l.length ≤ R+1 ∧ Tail 0 m rest ∧
    stack = l.map Command.write ++ rest) ∨
  (∃ k x y rest, k ≤ m ∧ Tail k m rest ∧ stack = .call k x y :: rest)

theorem Plan.initial (m R : ℕ) (s t : V) :
    Plan m R [.write s, .call m s t] := by
  left
  exact ⟨[s], [.call m s t], by simp, .cons (by omega) (by omega) .nil, rfl⟩

theorem Plan.length_le {m R : ℕ} {stack : Stack V} (h : Plan m R stack) :
    stack.length ≤ R + m + 2 := by
  rcases h with ⟨l, rest, hl, ht, rfl⟩ | ⟨k, x, y, rest, hk, ht, rfl⟩
  · simp only [List.length_append, List.length_map]
    have := ht.length_le
    omega
  · simp only [List.length_cons]
    have := ht.length_le
    omega

variable [LinearOrder V]

theorem Plan.call_advance {ask : Node V} {m R k : ℕ} {x y : V}
    {rest next : Stack V} {out : Option V} {c : ℕ}
    (hb : LeafBound ask m R) (hk : k ≤ m) (ht : Tail k m rest)
    (hs : (.inr (out,next),c) ∈ (step ask m (.call k x y :: rest)).support) :
    Plan m R next := by
  cases k with
  | zero =>
    have he : ((Sum.inr (out,next) : Bool ⊕ (Option V × Stack V)),c) =
        (Sum.inr (none,rest),0) := by
      simpa [step, Paid.ret] using hs
    cases he
    left
    exact ⟨[], rest, by simp, ht, rfl⟩
  | succ k =>
    simp only [step, Paid.send] at hs
    obtain ⟨⟨g,d⟩, hg, he⟩ := (PMF.mem_support_map_iff _ _ _).mp hs
    cases hc : (getCell g x y).2 with
    | inl l =>
      simp only [hc, Prod.mk.injEq, Sum.inr.injEq] at he
      rcases he with ⟨⟨_, hn⟩, _⟩
      subst next
      left
      exact ⟨l, rest, by have := hb x y g d hg l hc; omega,
        ht.lower (by omega), rfl⟩
    | inr z =>
      simp only [hc, Prod.mk.injEq, Sum.inr.injEq] at he
      rcases he with ⟨⟨_, hn⟩, _⟩
      subst next
      right
      exact ⟨k, x, z, .call k z y :: rest, by omega,
        .cons (by omega) (by omega) ht, rfl⟩

theorem Plan.advance {ask : Node V} {m R : ℕ} {stack next : Stack V}
    {out : Option V} {c : ℕ} (hb : LeafBound ask m R)
    (hp : Plan m R stack)
    (hs : (.inr (out,next),c) ∈ (step ask m stack).support) :
    Plan m R next := by
  rcases hp with ⟨l, rest, hl, ht, rfl⟩ | ⟨k, x, y, rest, hk, ht, rfl⟩
  · cases l with
    | cons v l =>
      have he : ((Sum.inr (out,next) : Bool ⊕ (Option V × Stack V)),c) =
          (Sum.inr (some v, l.map Command.write ++ rest),0) := by
        simpa [step, Paid.ret] using hs
      cases he
      left
      exact ⟨l, rest, by simp only [List.length_cons] at hl; omega, ht, rfl⟩
    | nil =>
      simp only [List.map_nil, List.nil_append] at hs
      cases ht with
      | nil => simp [step, Paid.ret] at hs
      | @cons lo hi k x y rest h1 h2 h3 =>
        exact Plan.call_advance hb h2 (h3.lower (by omega)) hs
  · exact Plan.call_advance hb hk ht hs

end PathPrinting.Balls.Stream
