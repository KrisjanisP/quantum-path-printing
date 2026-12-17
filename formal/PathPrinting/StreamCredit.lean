module

public import PathPrinting.CellCredit
public import PathPrinting.RetryCredit
public import PathPrinting.StreamPower

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

open SimpleGraph Hash CutPlan Scribe
variable {V : Type} [Fintype V] {G : SimpleGraph V} {s t : V} (p : G.Walk s t)
  (T a : ℕ) (c : V → ℕ) (f : V ↪ Bits (Direction.width (Fintype.card V)))
  (e : CutPacking (Fintype.card V)) (g : TagPacking (Fintype.card V))

def passCredit : WorkCell V T a → ℕ :=
  let n := Fintype.card V
  (scheme p T (a+3)).cellCredit (Direction.width n)
    (SeedWalk.trials (Direction.confidence n (a+3))) (memory n (a+3)) (counterCap n T)

theorem desk_credit :
    let R := atDesk p T a c f e g
    Amortized R.step (R.credit (passCredit p T a)) := by
  have hl : 0 < (scheme p T (a+3)).L := by
    change 0 < listSize (Fintype.card V) (a+3)
    unfold listSize SeedWalk.count
    omega
  intro R
  apply R.step_credit
  · exact CutPlan.start_credit _ _ _ _ _
  · intro z w
    exact Meter.tick_credit _ _ _ hl w

theorem writer_credit :
    ∃ φ, Amortized (writerStep p a c f e g) φ ∧
      φ none = 4*attempts (Fintype.card V) (a+2)+1 := by
  let n := Fintype.card V
  let R := fun i : ScaleSlot n => atDesk p i.val (a+2) c f e g
  let φ : ∀ i : ScaleSlot n, Desk V i.val (a+2) → ℕ :=
    fun i => (R i).credit (passCredit p i.val (a+2))
  refine ⟨phaseCredit (R := fun i : ScaleSlot n => Desk V i.val (a+2))
    φ (4*attempts n (a+2)),?_,rfl⟩
  simp only [writerStep]
  apply branch_credit
  · exact fun i => desk_credit p i.val (a+2) c f e g
  · intro i
    exact ((R i).credit_draw _ (R i).count le_rfl).le

/-- No correctness or size assumption. The zero-width fallback halts immediately. -/
theorem stream_credit (hr : G.Reachable s t) (a : ℕ) (c : V → ℕ) :
    ∃ φ, Amortized (streamStep hr a c) φ ∧
      φ none ≤ 4*attempts (Fintype.card V) (a+2)+1 := by
  simp only [streamStep]
  split
  · obtain ⟨φ,h,h₀⟩ := writer_credit (Classical.choice hr) a c (vertexLabels V)
      ((tapeLayouts _ (by assumption)).1) ((tapeLayouts _ (by assumption)).2)
    exact ⟨φ,h,h₀.le⟩
  · exact ⟨fun _ => 0,by intro x v y w h; simp [Paid.ret] at h,Nat.zero_le _⟩

end PathPrinting.Forest
