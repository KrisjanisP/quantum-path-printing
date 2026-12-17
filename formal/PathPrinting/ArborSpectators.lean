module

public import PathPrinting.ArborGuarded

@[expose] public section
noncomputable section
namespace PathPrinting.Physical.Halo

/-- The destination, then the leading reply, then the remaining replies in lane order. -/
def spectators (d r l : ℕ) (v : Word d) (ys : Replies r l) : Word (d+(r+l*r)) :=
  SeedWalk.joinDigits d (r+l*r) (v, SeedWalk.joinDigits r (l*r) (ys.1, fun k =>
    let p := (finProdFinEquiv : Fin l × Fin r ≃ Fin (l*r)).symm k
    ys.2 p.1 p.2))

theorem spectators_dest (d r l : ℕ) (v : Word d) (ys : Replies r l) (i : Fin d) :
    spectators d r l v ys (Fin.castAdd (r+l*r) i) = v i :=
  Fin.append_left _ _ _

theorem spectators_lead (d r l : ℕ) (v : Word d) (ys : Replies r l) (i : Fin r) :
    spectators d r l v ys (Fin.natAdd d (Fin.castAdd (l*r) i)) = ys.1 i := by
  simp only [spectators, SeedWalk.joinDigits, Equiv.coe_fn_mk, Fin.append_right, Fin.append_left]

theorem spectators_lane (d r l : ℕ) (v : Word d) (ys : Replies r l) (j : Fin l) (i : Fin r) :
    spectators d r l v ys (Fin.natAdd d (Fin.natAdd r (finProdFinEquiv (j,i)))) =
      ys.2 j i := by
  simp only [spectators, SeedWalk.joinDigits, Equiv.coe_fn_mk, Fin.append_right,
    Equiv.symm_apply_apply]

theorem spectators_zero (d r l : ℕ) (v : Word d) (ys : Replies r l) :
    indexBits _ (spectators d r l v ys) = 0 ↔ v = zero d ∧ ys = clearReplies r l := by
  have hd : digits (d+(r+l*r)) 0 = zero (d+(r+l*r)) := by
    funext i
    simp [digits_val, zero]
  have hz : indexBits _ (zero (d+(r+l*r))) = 0 := hd ▸ indexBits_digits _ 0
  rw [← hz, Equiv.apply_eq_iff_eq]
  constructor
  · intro h
    refine ⟨?_, Prod.ext ?_ ?_⟩
    · funext i
      simpa only [spectators_dest, zero] using congrFun h (Fin.castAdd (r+l*r) i)
    · funext i
      simpa only [spectators_lead, clearReplies, zero] using
        congrFun h (Fin.natAdd d (Fin.castAdd (l*r) i))
    · funext j i
      simpa only [spectators_lane, clearReplies, zero] using
        congrFun h (Fin.natAdd d (Fin.natAdd r (finProdFinEquiv (j,i))))
  · rintro ⟨rfl, rfl⟩
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [spectators_dest]
      rfl
    · refine Fin.addCases (fun k => ?_) (fun k => ?_) j
      · rw [spectators_lead]
        rfl
      · obtain ⟨⟨a,b⟩, rfl⟩ := (finProdFinEquiv : Fin l × Fin r ≃ Fin (l*r)).surjective k
        rw [spectators_lane]
        rfl

/-- Negate the nonzero flag computed from the destination and reply registers. -/
def silence (d r l : ℕ) (v : Word d) (ys : Replies r l) : Bool :=
  !(Blocks.Triad.sweep Blocks.Triad.listen (indexBits _ (spectators d r l v ys))
    (Ripple.program _ Ripple.nonzero) (Blocks.Triad.quiet false)).2

theorem silence_eq (d r l : ℕ) (v : Word d) (ys : Replies r l) :
    silence d r l v ys = decide (v = zero d ∧ ys = clearReplies r l) := by
  rw [silence, Blocks.Triad.listen_run]
  change (!(Ripple.Code.run _ (Ripple.blank _ false)).2.2) = _
  rw [Ripple.nonzero_run, Bool.false_xor]
  change (!decide (indexBits _ (spectators d r l v ys) ≠ 0)) = _
  rw [← decide_not]
  exact Bool.decide_congr (not_ne_iff.trans (spectators_zero d r l v ys))

end PathPrinting.Physical.Halo
