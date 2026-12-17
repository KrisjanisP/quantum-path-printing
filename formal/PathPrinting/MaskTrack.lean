module

public import PathPrinting.MaskLevel

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Thin
open SeedWalk Finset
variable {Ω I : Type} [Fintype Ω] [Nonempty Ω] {b : Ω → I → Bool}
    {r ν δ : ℝ} {a l : ℕ}

/-- The set presented to a mask can be chosen from the past. -/
theorem Layer.track (h : Layer b r ν δ a) (hl : 8*l*ν ≤ 1) (s : Finset I) :
    chance {w : Fin l → Ω | ¬ Regular (birth b w) r (slack l a) l s} ≤ l*δ := by
  let m (w : Fin l → Ω) (j : ℕ) := (pending (birth b w) j s).card
  let P (j : ℕ) (w : Fin l → Ω) :=
    |(m w (j+1):ℝ)-r*m w j| ≤ a+ν*m w j
  have step (j : Fin l) (w : Fin l → Ω) :
      chance {ω | ¬ P j (Function.update w j ω)} ≤ δ := by
    let t := pending (birth b w) j s
    apply le_trans _ (h.tail t)
    apply chance_mono
    intro ω hω ht
    have he := pending_next b (Function.update w j ω) s j
    rw [Function.update_self,pending_update] at he
    have he' : (m (Function.update w j ω) (j.val+1):ℝ) + (hits b ω t).card = t.card :=
      by exact_mod_cast he
    apply hω
    unfold P
    have hm : m (Function.update w j ω) j = t.card := congrArg card (pending_update b w s j ω)
    rw [hm,show (m (Function.update w j ω) (j.val+1):ℝ)-r*t.card =
      -(((hits b ω t).card:ℝ)-(1-r)*t.card) by linarith,abs_neg]
    exact ht
  apply le_trans _ (adaptive P step)
  apply chance_mono
  intro w hw hgood
  apply hw
  have hm : m w 0 = s.card := by simp [m,pending]
  have he := decay h.rate h.rel hl (m w) hgood
  rw [hm] at he
  exact he

end PathPrinting.Blocks.Thin
