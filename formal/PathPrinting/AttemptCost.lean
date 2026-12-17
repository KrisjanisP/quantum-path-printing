module

public import PathPrinting.Strategy

@[expose] public section
noncomputable section

namespace PathPrinting.Forest.Search

open scoped PathPrinting.GraphFlow

variable {V : Type} [Fintype V] {G : SimpleGraph V} (Q : Search G)

theorem attempt_cost (n k : ℕ) (p : Phase V k) (i : Q.Clock) (j : Q.Scale)
    (x y : V) (d : Option G.edgeSet) :
    Q.Within n k (5*(n*Q.rate i)) (fun e _ => Q.attempt (Q.slice e p) i j x y d) := by
  classical
  cases d with
  | none =>
    simpa [attempt, consider] using (Within.const (Q := Q) (n := n) (k := k)
      (m := 5*(n*Q.rate i)) (none : Option (V × V)))
  | some z =>
    let c := n * Q.rate i
    have ho : Q.Within n k (c+c) (fun e _ =>
        orient (net G) y (fun z => Q.present (Q.slice e p) i (some z) x) z) := by
      have h := (Q.present_cost n k p i (some z) x y).bind
        (fun a e _ => if a then none else if Q.present (Q.slice e p) i (some z) x ((net G).tail z)
          then some ((net G).tail z, (net G).head z)
          else some ((net G).head z, (net G).tail z))
        (l := c) (fun a => by
          cases a with
          | true => exact Within.const none
          | false =>
            exact (Q.present_cost n k p i (some z) x ((net G).tail z)).map
              (fun b => if b then some ((net G).tail z, (net G).head z)
                else some ((net G).head z, (net G).tail z)))
      simpa [c, orient] using h
    have hl (uv : V × V) : Q.Within n k (c+c+c) (fun e _ =>
        if 5*Q.lengthAt (Q.slice e p) i j x uv.1 ≤ 4*Q.lengthAt (Q.slice e p) i j x y ∧
          5*Q.lengthAt (Q.slice e p) i j uv.2 y ≤ 4*Q.lengthAt (Q.slice e p) i j x y
        then some uv else none) := by
      have h := (Q.length_cost n k p i j x y).bind
        (fun total e _ =>
          if 5*Q.lengthAt (Q.slice e p) i j x uv.1 ≤ 4*total ∧
            5*Q.lengthAt (Q.slice e p) i j uv.2 y ≤ 4*total then some uv else none)
        (fun total => (Q.length_cost n k p i j x uv.1).bind
          (fun left e _ =>
            if 5*left ≤ 4*total ∧ 5*Q.lengthAt (Q.slice e p) i j uv.2 y ≤ 4*total
            then some uv else none)
          (fun left => (Q.length_cost n k p i j uv.2 y).map
            (fun right => if 5*left ≤ 4*total ∧ 5*right ≤ 4*total then some uv else none)))
      simpa [c, Nat.add_assoc] using h
    have h := ho.bind (l := c+c+c)
      (fun o e _ => o.bind fun uv =>
        if 5*Q.lengthAt (Q.slice e p) i j x uv.1 ≤ 4*Q.lengthAt (Q.slice e p) i j x y ∧
          5*Q.lengthAt (Q.slice e p) i j uv.2 y ≤ 4*Q.lengthAt (Q.slice e p) i j x y
        then some uv else none)
      (fun o => by cases o with
        | none => exact Within.const _
        | some uv => exact hl uv)
    have heq : c+c+(c+c+c) = 5*(n*Q.rate i) := by simp [c]; ring
    rw [heq] at h
    simpa [attempt, consider] using h

end PathPrinting.Forest.Search
