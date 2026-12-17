module

public import PathPrinting.AnswerTape

@[expose] public section
noncomputable section
namespace PathPrinting.Physical
variable {A X : Type} {r l d : ℕ}

theorem xor_empty (x : Word r) : xorWord (zero r) x = x := by
  funext i
  simp [zero,xorWord]

theorem xor_clear (x : Word r) : xorWord x (zero r) = x := by
  funext i
  simp [zero,xorWord]

namespace Batch
variable (B : Batch A X r l d) (O : A → Word r) (x : X) (w : Word d)

theorem sweep_apply (y : Word r) (is : List (Fin l)) (hn : is.Nodup)
    (ys : Fin l → Word r) :
    B.sweep O is ((x,w),y,ys) = ((x,w),y,fun i =>
      if i ∈ is then xorWord (ys i) (O (B.rest x y i)) else ys i) := by
  induction is generalizing ys with
  | nil => simp [sweep]
  | cons i is ih =>
    obtain ⟨hi,hs⟩ := List.nodup_cons.mp hn
    change B.sweep O is ((x,w),y,Function.update ys i
      (xorWord (ys i) (O (B.rest x y i)))) = _
    rw [ih hs]
    congr 2
    funext j
    by_cases hj : j = i
    · subst j
      simp [hi]
    · simp [hj]

theorem filled :
    ((B.lead O).trans (B.sweep O (List.finRange l))) ((x,w),clearReplies r l) =
      ((x,w),O (B.first x),fun i => O (B.rest x (O (B.first x)) i)) := by
  change B.sweep O (List.finRange l)
    ((x,w),xorWord (zero r) (O (B.first x)),fun _ => zero r) = _
  rw [xor_empty,sweep_apply _ _ _ _ _ _ (List.nodup_finRange l)]
  simp [xor_empty]

theorem clean : B.run O ((x,w),clearReplies r l) =
    ((x,xorWord w (B.answer O x)),clearReplies r l) := by
  let c := (B.lead O).trans (B.sweep O (List.finRange l))
  change c.symm (B.copy (c ((x,w),clearReplies r l))) = _
  apply c.symm_apply_eq.mpr
  unfold c
  rw [B.filled,B.filled]
  rfl

end Batch
end PathPrinting.Physical
