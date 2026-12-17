module

public import PathPrinting.BudgetIssue
public import PathPrinting.PrintCompose
public import PathPrinting.PrintDepth

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Scheme
open SimpleGraph GraphFlow Balls Slots Paid Ten

variable {V I : Type} [Fintype V] {G D : SimpleGraph V} {s t x y : V}
  {p : G.Walk s t} {w : D.Walk x y} {c : V → ℕ} {β μ a M δ ε : ℝ} {C : Scheme}
  {read : Fetch V I} {X : Fin 10 → ℝ} {F : Script.Maker V I} {n m k : ℕ}

def Output (C : Scheme) (G : SimpleGraph V) (c : V → ℕ) (a : ℝ)
    (D : SimpleGraph V) (read : Fetch V I) (x y : V) (d : ℕ) (z : Script.Result V I) (T : ℝ) :=
  Delivered D read x y d z ∧ C.Invoice G c a D x y (T+d*(1+(C.fee:ℝ)))

/-- First bound the unrestricted observation, including one tick per
write and one verifier fee per emission. `dry_required` can then transfer
it to the actual stopped writer, including equality at the deadline. -/
theorem Sound.finishes (h : C.Sound p c β μ a M δ) (hw : TrueCall G s t w μ)
    (hl : 0 < w.length) (hx : Readings G (weight c) x y w.length C.R.reach C.N a X)
    (hs : reserve D x y ≤ C.ζ*w.length) (hm : C.B*potential C.N X ≤ m)
    (hf : (F D read x y).Fits n)
    (ho : Ensures (F D read x y).eval (C.Output G c a D read x y w.length) ε) :
    (Script.runner F n C.fee).Finishes D read x y w.length m ε := by
  let T := (m:ℝ) - w.length*(1+(C.fee:ℝ))
  have hr : Meets (Script.load read |>.run n (fun r => F D r x y))
      (Delivered D read x y w.length) T ε := by
    rw [Script.load_run,hf.run]
    apply ho.meets
    rintro z t ⟨hd,hb⟩
    exact ⟨hd,le_sub_iff_add_le.mpr ((h.within hw hl hx hs hb).trans hm)⟩
  refine ⟨T + w.length*((1:ℕ):ℝ),?_,Scribe.surcharge_meets hr ?_⟩
  · simp only [Script.runner,T,Nat.cast_one]
    exact le_of_eq (by ring)
  · rintro z ⟨_,q,hq,hspell⟩
    exact hspell.length.le.trans hq.le

/-- One less active frame suffices on a required deletion. A second
equal-length descent there would contradict its small reserve. -/
theorem Sound.backed_of [DecidableEq V] (h : C.Sound p c β μ a M δ)
    (hw : TrueCall G s t w μ) (hl : 0 < w.length) (hr : Represents D read)
    (hk : Enough C.R w.length (C.mark D x y) (k+1))
    (hf : ∀ D read x y, (F D read x y).Fits n)
    (ih : ∀ {D' : SimpleGraph V} {w' : D'.Walk x y} {read' : Fetch V I},
      TrueCall G s t w' μ → Represents D' read' → Enough C.R w'.length (C.mark D' x y) k →
      0 < w'.length → w'.length = w.length → reserve D' x y ≤ C.ζ*w'.length →
      ∀ X, Readings G (weight c) x y w'.length C.R.reach C.N a X → C.mark D x y = true →
      Ensures (F D' read' x y).eval (C.Output G c a D' read' x y w'.length) ε) :
    C.Backed G c a D read x y (Script.runner F n C.fee) ε := by
  intro hb X hX m hm
  rw [hb] at hk
  apply Runner.required_of_small hw.witness hl
  intro e q Z he hlen hq hZ hsmall
  have hw' := hw.removed (D.deleteEdges_le _) he hq
  have hs : reserve (D.deleteEdges {e.val}) x y ≤ C.ζ*q.length := by
    rw [reserve_eq hZ,← hq.1,hlen]
    rwa [hlen] at hsmall
  have hpos : 0 < q.length := by omega
  have hmark : C.mark (D.deleteEdges {e.val}) x y = false := by
    apply Bool.eq_false_iff.mpr
    rw [ne_eq,marked_iff,← hq.1]
    exact not_le.mpr (hs.trans_lt (mul_lt_mul_of_pos_right h.cutoff.2.2 (by positivity)))
  have he' : Enough C.R q.length (C.mark (D.deleteEdges {e.val}) x y) k := by
    rw [hmark,hlen]
    exact hk.dry
  rw [← hw.witness.1,← hlen] at hX
  exact h.finishes hw' hpos hX hs hm (hf _ _ _ _)
    (ih hw' (hr.delete _) he' hpos hlen hs X hX hb)

theorem Sound.backed [DecidableEq V] (h : C.Sound p c β μ a M δ)
    (hw : TrueCall G s t w μ) (hl : 0 < w.length) (hr : Represents D read)
    (hk : Enough C.R w.length (C.mark D x y) (k+1))
    (hf : ∀ D read x y, (F D read x y).Fits n)
    (ih : ∀ {D : SimpleGraph V} {x y : V} {w : D.Walk x y} {read : Fetch V I},
      TrueCall G s t w μ → Represents D read → Enough C.R w.length (C.mark D x y) k →
      Ensures (F D read x y).eval (C.Output G c a D read x y w.length) ε) :
    C.Backed G c a D read x y (Script.runner F n C.fee) ε :=
  h.backed_of hw hl hr hk hf (fun hw' hr' hk' _ _ _ _ _ _ => ih hw' hr' hk')

end PathPrinting.Electrical.Scheme
