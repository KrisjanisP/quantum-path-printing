module

public import PathPrinting.StreamPower
public import PathPrinting.WritePrefix
public import PathPrinting.BlindCell

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

open SimpleGraph Hash SeedWalk Terminal
variable {V : Type} [Fintype V] {G : SimpleGraph V} {s t : V}

theorem atDesk_independent (p q : G.Walk s t) (T a : ℕ) (c : V → ℕ)
    (f : V ↪ Bits (Direction.width (Fintype.card V)))
    (e : CutPacking (Fintype.card V)) (g : TagPacking (Fintype.card V)) :
    atDesk q T a c f e g = atDesk p T a c f e g := by
  let n := Fintype.card V
  exact (controller p T a c f).reindex_writer q (fun z : CurrentPair n a => seeds e z.1)
    (fun z => seeds g z.2) (attempts n a) T (a+3) n (2*n^2) (1/(n:ℝ)^(a+2))

/-- Invariance holds for the whole kernel on arbitrary cells. In
particular it applies to the partial stream on early interruption. -/
theorem writer_independent (p q : G.Walk s t) (a : ℕ) (c : V → ℕ)
    (f : V ↪ Bits (Direction.width (Fintype.card V)))
    (e : CutPacking (Fintype.card V)) (g : TagPacking (Fintype.card V)) :
    writerStep q a c f e g = writerStep p a c f e g := by
  have h {A S : Type} [Fintype A] [Nonempty A] {P R : Scribe.Retry V A S}
      (he : P = R) : HEq P.step R.step := by cases he; rfl
  have he (i : ScaleSlot (Fintype.card V)) :
      (atDesk q i.val (a+2) c f e g).step = (atDesk p i.val (a+2) c f e g).step :=
    eq_of_heq (h (atDesk_independent p q _ _ c f e g))
  simp only [writerStep,he]
  rfl

/-- Every interrupted prefix has a supported completion in the
uninterrupted experiment. This is a support statement, not an assertion
that a faulty run writes a prefix of a shortest path. -/
theorem stream_prefix (hr : G.Reachable s t) (a : ℕ) (c : V → ℕ) (K M : ℕ)
    (ha : a+22 ≤ Nat.clog 2 (Fintype.card V))
    (w : (Option Bool × List V) × ℕ) (hw : w ∈ (streamProgram hr a c K M).support) :
    let n := Fintype.card V
    let b := tapeLayouts n (by unfold n; omega)
    let cap := powerCutoff n K M
    ∃ z ∈ (onlineLaw hr a c (vertexLabels V) b.1 b.2).support,
      w.1.2 <+: z.1 ∧
      (if z.2 ≤ cap then w = ((some true,z.1),z.2) else w.1.1 = none ∧ w.2 = cap) := by
  intro n b cap
  have hn : 0 < Nat.clog 2 (Fintype.card V) := by omega
  obtain ⟨z,hz,hp,hc⟩ := Scribe.limited_prefix _ _ _ _ w hw
  simp only [streamStep,dite_eq_left hn] at hz
  rw [writer_eq _ _ _ _ _ _ hr ha] at hz
  obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
  exact ⟨y,hy,hp,hc⟩

end PathPrinting.Forest
