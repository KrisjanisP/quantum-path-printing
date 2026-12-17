module

public import PathPrinting.WalkPulse

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

open Schedule MeasureTheory ProbabilityTheory
open scoped GraphFlow

def uniformSymbol (A : Type) [Fintype A] [Nonempty A] : PMF A :=
  let _ : MeasurableSpace A := ⊤
  let _ : MeasurableSingletonClass A := ⟨fun _ => trivial⟩
  (uniformOn (Set.univ : Set A)).toPMF

inductive Instruction (V A : Type) [Fintype V] [Fintype A] [Nonempty A] : Pricing where
  | read {X : Type} {p : PMF X} {w : ℕ} (ok : Pulse V X p w) : Instruction V A X p w
  | seed : Instruction V A A (uniformSymbol A) 0

/-- No seed instructions inside a measurement block. For a row the
continuation sees only the ratio of a bounded tally to the row length. -/
inductive TallyCode (V X : Type) [Fintype V] : Type 1 where
  | stop (x : X)
  | reserve (w : ℕ) (next : TallyCode V X)
  | edge {G : SimpleGraph V} (Q : Search G) (i : Q.Row)
      (next : Option G.edgeSet → TallyCode V X)
  | row (p : PMF Bool) (n w : ℕ)
      (ok : Pulse V Bool p w) (next : ℝ → TallyCode V X)

namespace TallyCode

variable {V X : Type} [Fintype V] (A : Type) [Fintype A] [Nonempty A]

def lower : TallyCode V X → Recipe (Instruction V A) X
  | .stop x => .stop x
  | .reserve w t => .reserve w t.lower
  | .edge Q i f => .ask _ _ (.read (.edge Q i)) (fun e => (f e).lower)
  | .row _ n _ ok f =>
      Recipe.tally (Instruction.read ok) n (fun z => (f z).lower) n 0 (by simp)

def Fits : TallyCode V X → ℕ → Prop
  | .stop _, _ => True
  | .reserve w t, m => w ≤ m ∧ t.Fits (m-w)
  | .edge _ i f, m =>
      let w := steps (longClock i.1) 17
      w ≤ m ∧ ∀ e, (f e).Fits (m-w)
  | .row _ n w _ f, m => n*w ≤ m ∧ ∀ z, (f z).Fits (m-n*w)

theorem within {t : TallyCode V X} {m : ℕ} (h : t.Fits m) :
    (t.lower A).Within m := by
  induction t generalizing m with
  | stop => trivial
  | reserve w t ih => exact ⟨h.1,ih h.2⟩
  | edge Q i f ih => exact ⟨h.1,fun e => ih e (h.2 e)⟩
  | row ν n w ok f ih =>
    rw [lower]
    exact Recipe.tally_within _ _ _ _ h.1 (fun z => ih z (h.2 z))

/-- Each numeric field of a row in progress is bounded by the initial
budget. A zero-length row terminates without using its unit price. -/
def Fields : TallyCode V X → ℕ → Prop
  | .stop _, _ => True
  | .reserve w t, M => w ≤ M ∧ t.Fields M
  | .edge _ i f, M => steps (longClock i.1) 17 ≤ M ∧ ∀ e, (f e).Fields M
  | .row _ n w _ f, M => n ≤ M ∧ (0 < n → w ≤ M) ∧ ∀ z, (f z).Fields M

theorem fields {t : TallyCode V X} {m M : ℕ} (h : t.Fits m) (hm : m ≤ M) :
    t.Fields M := by
  induction t generalizing m with
  | stop => trivial
  | reserve w t ih => exact ⟨h.1.trans hm,ih h.2 ((Nat.sub_le _ _).trans hm)⟩
  | edge Q i f ih => exact ⟨h.1.trans hm,fun e => ih e (h.2 e) ((Nat.sub_le _ _).trans hm)⟩
  | row ν n w ok f ih =>
    have hw : n*w ≤ M := h.1.trans hm
    exact ⟨(Nat.le_mul_of_pos_right _ ok.positive).trans hw,
      fun hn => (Nat.le_mul_of_pos_left _ hn).trans hw,
      fun z => ih z (h.2 z) ((Nat.sub_le _ _).trans hm)⟩

end TallyCode
end PathPrinting.Forest
