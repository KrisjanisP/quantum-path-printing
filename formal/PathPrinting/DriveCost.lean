module

public import PathPrinting.Strategy

@[expose] public section

namespace PathPrinting.Forest.Search

variable {V : Type} [Fintype V] {G : SimpleGraph V} (Q : Search G)

theorem drive_cost (n k : ℕ)
    (hit : Q.Observations k → ℕ → Bool → V → V → Bool)
    (split : Q.Observations k → Q.Samples → ℕ → V → V → Option (V × V))
    (a b : ℕ)
    (hh : ∀ f t x y, Q.Within n k a (fun e _ => hit e f t x y))
    (hs : ∀ f x y, Q.Within n k b (fun e ω => split e ω f x y))
    (l : ℕ) (x y : V) :
    Q.Within n k (l*(2*a+b)) (fun e ω => drive Q.P (hit e) (split e ω) l x y) := by
  induction l generalizing x y with
  | zero =>
    simpa [drive] using (Within.const (Q := Q) (n := n) (k := k) (m := 0) (none : Option (V × V)))
  | succ l ih =>
    have hmain := (hh l false x y).bind
      (l := b + (a + l*(2*a+b)))
      (fun z e ω => if z then
        match split e ω l x y with
        | none => none
        | some (u,v) => if hit e l true x u then drive Q.P (hit e) (split e ω) l x u
          else if Q.P s(u,v) then some (u,v) else drive Q.P (hit e) (split e ω) l v y
        else none) (by
          intro z
          cases z with
          | false => exact Within.const _
          | true =>
            simp only [ite_true]
            refine (hs l x y).bind
              (l := a + l*(2*a+b))
              (fun z e ω => match z with
                | none => none
                | some (u,v) => if hit e l true x u then drive Q.P (hit e) (split e ω) l x u
                  else if Q.P s(u,v) then some (u,v) else drive Q.P (hit e) (split e ω) l v y) ?_
            intro z
            cases z with
            | none => exact Within.const _
            | some uv =>
              obtain ⟨u,v⟩ := uv
              refine (hh l true x u).bind (l := l*(2*a+b))
                (fun z e ω => if z then drive Q.P (hit e) (split e ω) l x u
                  else if Q.P s(u,v) then some (u,v) else drive Q.P (hit e) (split e ω) l v y) ?_
              intro z
              cases z with
              | true => simpa using ih x u
              | false =>
                by_cases hp : Q.P s(u,v)
                · simpa [hp] using (Within.const (Q := Q) (n := n) (k := k)
                    (m := l*(2*a+b)) (some (u,v)))
                · simpa [hp] using ih v y)
    convert hmain using 1
    · ring
    · funext e ω
      rfl

end PathPrinting.Forest.Search
