module

public import PathPrinting.Strategy
public import PathPrinting.Ladder

@[expose] public section
noncomputable section

namespace PathPrinting.Forest.Search
open SimpleGraph

variable {V : Type} [Fintype V] {G : SimpleGraph V} (Q : Search G)

theorem ladder_cost (n k : ℕ) (i : Q.Clock) (f : Fin (rounds V)) (x y : V) :
    Q.Within n k ((Q.b+2)*(n*Q.rate i))
      (fun e _ => Q.scaleAt (Q.ladder e f) i x y) := by
  classical
  have aux : ∀ r j, Q.Within n k (r*(n*Q.rate i))
      (fun e _ => scanScale (Q.b+1) (fun z => Q.signal (Q.ladder e f) i z false x y) j r) := by
    intro r
    induction r with
    | zero =>
      intro j
      simpa [scanScale] using
        (Within.const (Q := Q) (n := n) (k := k) (m := 0) (Fin.last (Q.b+1)))
    | succ r ih =>
      intro j
      by_cases hj : j ≤ Q.b+1
      · let idx : Q.Scale := ⟨j,Nat.lt_succ_of_le hj⟩
        have htest := Q.signal_cost n k (some (f,.inl 2)) i idx false x y
        have hb := htest.bind (l := r*(n*Q.rate i))
          (fun a e _ => if 1/2 ≤ a then idx else
            scanScale (Q.b+1) (fun z => Q.signal (Q.ladder e f) i z false x y) (j+1) r)
          (by
            intro a
            by_cases ha : 1/2 ≤ a
            · simp only [ite_eq_left ha]
              exact (Within.const (Q := Q) (n := n) (k := k)
                (m := r*(n*Q.rate i)) idx)
            · simp only [ite_eq_right ha]
              exact ih (j+1))
        simpa [scanScale, hj, idx, ladder, Nat.succ_mul, Nat.add_comm] using hb
      · simpa [scanScale, hj] using
          (Within.const (Q := Q) (n := n) (k := k)
            (m := (r+1)*(n*Q.rate i)) (Fin.last (Q.b+1)))
  have h := aux (Q.b+2) 0
  have heq : (fun (e : Q.Observations k) (_ : Q.Samples) => scanScale (Q.b+1)
      (fun z => Q.signal (Q.ladder e f) i z false x y) 0 (Q.b+2)) =
      (fun (e : Q.Observations k) (_ : Q.Samples) => Q.scaleAt (Q.ladder e f) i x y) := by
    funext e ω
    exact scanScale_eq _
  rw [← heq]
  exact h

end PathPrinting.Forest.Search
