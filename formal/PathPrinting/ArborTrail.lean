module

public import PathPrinting.ArborTry
public import PathPrinting.ArborPick

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Search
open SimpleGraph Dialogue

variable {V : Type} [Fintype V] {F : SimpleGraph V} (Q : Search F)
    (P : Sym2 V → Bool) (n k : ℕ) (i : Q.Clock) (f : Fin (rounds V)) (x y : V)

theorem wider_retry (j : Q.Scale) (s r : ℕ) :
    Q.Agrees P n k (Genuine F) (Q.retryScan n k i f j x y s r)
      ((Q.wide P).retryScan n k i f j x y s r) := by
  have hd (t : Fin k) : Q.Agrees P n k (Genuine F) (Q.drawCheck n k i f j x y t)
      ((Q.wide P).drawCheck n k i f j x y t) := by
    unfold drawCheck
    apply Inclusion.Matches.ask
    intro d
    exact Q.wider_attempt P n k (some (f,.inr t)) i j x y d
  induction r generalizing s with
  | zero => exact .stop trivial
  | succ r ih =>
    erw [retryScan,retryScan]
    split
    · apply (hd _).bind
      rintro (_|uv) h
      · exact ih _
      · exact .stop h
    · exact .stop trivial

theorem wider_split :
    Q.Agrees P n k (Genuine F) (Q.splitScan n k i f x y)
      ((Q.wide P).splitScan n k i f x y) :=
  (Q.wider_climb P n k i f x y).chain fun j => Q.wider_retry P n k i f x y j 0 k

variable (hp : ∀ {u v}, F.Adj u v → P s(u,v) = Q.P s(u,v))
include hp

theorem wider_round :
    Q.Agrees P n k (fun _ => True) (Q.roundScan n k i f x y)
      ((Q.wide P).roundScan n k i f x y) := by
  unfold roundScan
  apply (Q.wider_hit P n k i f false x y).chain
  rintro (_|_)
  · exact .stop trivial
  · simp only [↓reduceIte]
    apply (Q.wider_split P n k i f x y).bind
    rintro (_ | ⟨u,v⟩) h
    · exact .stop trivial
    · erw [decideSplit,decideSplit]
      apply (Q.wider_hit P n k i f true x u).chain
      intro z
      have he : (Q.wide P).P s(u,v) = Q.P s(u,v) := hp h
      rw [he]
      split
      · exact .stop trivial
      split <;> exact .stop trivial

theorem wider_drive (l : ℕ) :
    Q.Agrees P n k (fun _ => True) (Q.driveScan n k i l x y)
      ((Q.wide P).driveScan n k i l x y) := by
  induction l generalizing x y with
  | zero => exact .stop trivial
  | succ l ih =>
    erw [driveScan,driveScan]
    split
    · apply (Q.wider_round P n k i _ x y hp).chain
      rintro (_|⟨_|_,u,v⟩)
      · exact .stop trivial
      · exact ih _ _
      · exact .stop trivial
    · exact .stop trivial

/-- Every reply in the input graph induces exactly the same control
flow in the public scan. Only the marked status of genuine edges matters. -/
theorem wider_first :
    Q.Agrees P n k (fun _ => True) (Q.firstScan n k x y) ((Q.wide P).firstScan n k x y) := by
  unfold firstScan
  apply (Q.wider_clock P n k 0 (Q.K+1)).chain
  rintro (_|i)
  · exact .stop trivial
  · erw [afterClock,afterClock]
    apply (Q.wider_drive P n k i x y hp _).chain
    intro o
    exact .stop trivial

end PathPrinting.Forest.Search
