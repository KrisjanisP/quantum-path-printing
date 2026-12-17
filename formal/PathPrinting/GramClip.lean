module

public import PathPrinting.GramBins
public import PathPrinting.GramShrink
public import PathPrinting.GramHistory

@[expose] public section
noncomputable section
namespace PathPrinting.Deferred.Panel
variable {I X D H A Y : Type} [Fintype I] [Fintype X] [Fintype Y]
    [Fintype D] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {o : X → I → A} {T : ℕ}

/-- Compress each output sector separately. The new dimension depends
only on the number of tested inputs, addresses, rounds and output labels. -/
theorem compress (k : D → Y) {v : Place I X T → Bank D H} (h : Valid o v) :
    ∃ w : Place I X T → Room I X Y T, Valid o w ∧
      ∀ z y, ‖w z y‖ = ‖bin k y (v z)‖ := by
  choose g hi hn he using fun y => gram_shrink (fun z => bin k y (v z))
  let w : Place I X T → Room I X Y T := fun z => WithLp.toLp 2 fun y => g y z
  refine ⟨w,h.transport ?_ ?_,fun z y => hn y z⟩
  · intro z z'
    rw [PiLp.inner_apply]
    exact (Finset.sum_congr rfl fun y _ => hi y z z').trans (bin_inner k (v z) (v z'))
  · intro z z' hz
    exact PiLp.ext fun y => he y _ _ (congrArg (bin k y) hz)

variable {V : Type} [DecidableEq V]

/-- Regroup the final histories by a finite set of tested strings.
Discarding distinctions between other outputs cannot lower the tested masses. -/
theorem fit (o : X → I → A) (out : Y → List V) (encode : List V → Y)
    (he : ∀ y, encode (out y) = y)
    {d : (I → A) → PMF (List V)} (hd : Measured T d) :
    ∃ w : Place I X T → Room I X Y T, Valid o w ∧
      ∀ x y, (d (o x) (out y)).toReal ≤ score out w x (out y) := by
  cases hd with
  | byPress p =>
    let k := encode ∘ p.printed T
    obtain ⟨w,hw,hn⟩ := compress k (valid_history p o T)
    refine ⟨w,hw,fun x y => ?_⟩
    rw [← history_read p o T]
    simp only [score,hn]
    exact bin_read k (p.printed T) out (out y)
      (fun a ha => by simp [k,ha,he]) (fun i => history p o T (false,Fin.last T,x,i))

end PathPrinting.Deferred.Panel
