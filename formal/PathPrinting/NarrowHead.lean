module

public import PathPrinting.CallWidth
public import PathPrinting.SeedHead

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

variable {V A X Y : Type} [Fintype V] [Fintype A] [Nonempty A] {u d : ℕ} {b : Bool}

/-- The phase fixes whether to draw a fresh pair, before consulting
the residual budget. A plain tick has just one table. -/
def Token (A : Type) : Bool → Type
  | false => Unit
  | true => A

def launch : (b : Bool) → (Token A b → Paid X) → Paid X
  | false, f => f ()
  | true, f => (SeedWalk.uniformCall A).seq f

def officeDraw {S : Type} {k j : ℕ} (x : Scribe.Office A S k j) :=
  x.2.isNone && decide (0 < x.1.val)

def phaseDraw {I : Type} {S : I → Type} (mode : ∀ i, S i → Bool) : Scribe.Phases S → Bool
  | none => false
  | some ⟨i,x⟩ => mode i x

def NarrowHead (V A : Type) [Fintype V] [Fintype A] [Nonempty A]
    {X : Type} (p : Paid X) (u d : ℕ) (b : Bool) (P : Pricing := WalkDraw V) : Prop :=
  ∃ f : Token A b → Paid X, (∀ a, Narrow V (f a) u d P) ∧ p = launch b f

theorem NarrowHead.plain {P : Pricing} {p : Paid X} (h : Narrow V p u d P) :
    NarrowHead V A p u d false P := ⟨fun _ => p,fun _ => h,rfl⟩

theorem NarrowHead.send {P : Pricing} {p : Paid X} (h : NarrowHead V A p u d b P) (g : X → Y) :
    NarrowHead V A (p.send g) u d b P := by
  obtain ⟨f, hf, rfl⟩ := h
  refine ⟨fun a => (f a).send g, fun a => (hf a).send g, ?_⟩
  cases b
  · rfl
  · exact Paid.send_seq _ _ _

theorem NarrowHead.retry {P : Pricing} {S : Type} (R : Scribe.Retry V A S)
    (hr : ∀ a, Narrow V (R.root a) u d P)
    (hp : ∀ a w s, Narrow V (R.pass a w s) u d P)
    (x : R.State) : NarrowHead V A (R.step x) u d (officeDraw x) P := by
  rcases x with ⟨i, _ | ⟨a,w,j,s⟩⟩
  · cases h : i.val with
    | zero =>
      rw [show officeDraw ((i,none) : R.State) = false by simp [officeDraw,h]]
      apply NarrowHead.plain
      simpa [Scribe.Retry.step, h] using
        (Narrow.ret (P := P) (V := V) (u := u) (d := d) (Sum.inl true : Tick V R.State))
    | succ n =>
      rw [show officeDraw ((i,none) : R.State) = true by simp [officeDraw,h]]
      refine ⟨fun a => (R.root a).send (R.beginPass n a),
        fun a => (hr a).send _, ?_⟩
      simp only [Scribe.Retry.step,h,launch]
      rfl
  · apply NarrowHead.plain
    cases h : j.val with
    | zero =>
      simpa [Scribe.Retry.step, h] using
        (Narrow.ret (P := P) (V := V) (u := u) (d := d) (R.finish i.val a w false))
    | succ n =>
      simpa [Scribe.Retry.step, h] using (hp a w s).send (R.advance i.val a w n)

theorem NarrowHead.branch {P : Pricing} {I : Type} {S : I → Type} (first : Paid I)
    (program : ∀ i, Scribe V (S i)) (start : ∀ i, S i)
    (mode : ∀ i, S i → Bool)
    (h : Narrow V first u d P) (hk : ∀ i x, NarrowHead V A (program i x) u d (mode i x) P)
    (x : Scribe.Phases S) :
    NarrowHead V A (Scribe.branch first program start x) u d (phaseDraw mode x) P := by
  rcases x with _ | ⟨i,x⟩
  · rw [Scribe.branch]
    exact NarrowHead.plain (h.send _)
  · rw [Scribe.branch]
    exact (hk i x).send _

end PathPrinting.Forest
