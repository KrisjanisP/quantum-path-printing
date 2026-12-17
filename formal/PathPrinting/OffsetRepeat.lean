module

public import PathPrinting.OffsetTrace

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Beam.Bench
open Physical Spool Ten

variable {V A A' : Type} [Fintype V] {G : SimpleGraph V} {p l r r' u u' : ℕ}
  {P : Ports G p} {B : Adapter V A p r l} {O : A → Word r}
  {B' : Adapter V A' p r' l} {O' : A' → Word r'}

/-- The default tape starts all false. Each request carries its own cuts. -/
def ofSupplies (hb : B.Supplies O P) (hp : 2 ≤ 2^p)
    (hc : ∀ v, Forest.ports G v ≤ 2^p) (label : V ↪ Word u) : Bench P B O u :=
  ⟨hb,hp,hc,label,fun _ _ _ _ => false⟩

variable (b : Bench P B O u) (b' : Bench P B' O' u')

/-- At fixed ports and reverse scan length, both the reply law and all
driver counters are independent of the bench. -/
theorem issue_congr {X : Type} {μ : PMF X} {w : ℕ} {z : Bounds} (op : (Menu P z).Item X μ w) :
    b.issue op = b'.issue op := by
  rcases op with ⟨(⟨C,D,hd,x,y,q,i⟩|⟨C,D,hd,x,y,q,i⟩|_),t⟩ | (⟨D,C,hc,x,y,hne,q,t⟩|⟨x,i⟩)
  · simp [issue,read_eq]
  · simp [issue,read_eq]
  · rfl
  · simp [issue,read_eq]
  · simp [issue,jack_eq _ b.supplied,jack_eq _ b'.supplied]

theorem kit_congr (z : Bounds) : b.kit z = b'.kit z := by
  have hr : @(b.kit z).run = @(b'.kit z).run := by
    funext X μ w op
    exact b.issue_congr b' op
  generalize b.kit z = k at hr ⊢
  generalize b'.kit z = k' at hr ⊢
  cases k
  cases k'
  cases hr
  rfl

/-- The full raw log agrees when the initial timer scratch is held fixed. -/
theorem run_congr [DecidableEq V] {R : Rules} {g n : ℕ} {β α : ℝ}
    (q : Circuits R n) (h : Public R g n β α) (s t : V) (K : ℕ) (M : ℝ)
    (x : Scratch R n) : b.run q h s t K M x = b'.run q h s t K M x := by
  unfold run
  rw [b.kit_congr b']

/-- The chronological settings themselves agree. Repricing can still
depend on the width of the chosen vertex labels. -/
theorem record_congr [DecidableEq V] {R : Rules} {g n : ℕ} {β α : ℝ}
    (q : Circuits R n) (h : Public R g n β α) (s t : V) (K : ℕ) (M : ℝ)
    (x : Scratch R n) : b.record q h s t K M x = b'.record q h s t K M x := by
  unfold record
  rw [b.kit_congr b']

end PathPrinting.Electrical.Beam.Bench
