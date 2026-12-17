module

public import PathPrinting.Archive
public import PathPrinting.FrameChain
public import PathPrinting.StackWidths
public import PathPrinting.StampCodec

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

open SimpleGraph Hash Direction
variable {V I : Type} [Fintype V] {G : SimpleGraph V} {s t : V} {c : V → ℕ}

namespace CutPlan.Entries.Archive
variable {Q : CutPlan G} {σ : Q.Seeds} {r L : ℕ} {E : Q.Entries σ I}
  {p : I → Option I} {f : V ↪ Bits r} {τ : Fin L → Seed r}
  {D : E.Archive c p f τ} {i : I} {stack : List (Frame r L)}

/-- Every saved code pays against its own nearest strict checkpoint.
An uncoded frame leaves the active mass unchanged, including along
arbitrarily long runs of skipped levels. -/
theorem Live.chain (h : D.Live i stack) (hc : ∀ x, 1 ≤ c x)
    {w : ℕ} (hw : 1 + Q.L*Q.N^16 < 2^w) :
    ∃ M ≤ ∑ z, c z, Frame.Chain w M stack (E.mass c (D.nearest i)) := by
  induction h with
  | @root i rem h hr =>
    have hp := D.parentless h
    rw [(D.first i hp).2,show D.nearest i = i by simp [nearest,marked,hp]]
    exact ⟨_,E.mass_le c i,.skip (.start (E.mass_pos c hc i)) (hr.trans_lt hw)⟩
  | @push i u rem s _ h hr ih =>
    obtain ⟨M,hM,htail⟩ := ih
    have hp := D.parent h
    refine ⟨M,hM,?_⟩
    cases ht : D.tag i with
    | none =>
      rw [show D.nearest i = D.nearest u by simp [nearest,marked,hp,ht]]
      exact .skip htail (hr.trans_lt hw)
    | some a =>
      rw [show D.nearest i = i by simp [nearest,marked,ht]]
      obtain ⟨hfit,hpay⟩ := D.payload hp ht
      exact .save htail (hr.trans_lt hw) a hfit (E.mass_pos c hc i) hpay

end CutPlan.Entries.Archive

/-- Combined encoding of the live first-disabling levels and top-first
frames. The frame count is supplied by the controller. No suspended
vertex, graph, route or measurement table occurs in the bit string. -/
theorem stack_image (q : G.Walk s t) (hq : q.IsPath) (T a : ℕ)
    (hu : T ≤ 8*q.length) (hn : a+17 ≤ Nat.clog 2 (Fintype.card V))
    (hc : ∀ v, 1 ≤ c v) (hw : ∑ v, c v ≤ 2*(Fintype.card V)^2)
    (hv : (scheme q T a).Valid) :
    let n := Fintype.card V
    let Q := scheme q T a
    let r := width n
    let L := SeedWalk.trials (confidence n a)
    ∀ {σ : Q.Seeds} {E : Q.Entries σ I} {p : I → Option I} {f : V ↪ Bits r}
      {τ : Fin L → Seed r} {D : E.Archive c p f τ} {i stack}, D.Live i stack →
      ∀ x k, k ≤ Q.m → ∀ tail,
        let w := 3*baseLog n
        let A := Q.stamps σ x k
        let bs := putArray w A ++ Frame.bits (frameWidth n) stack
        let decoded := getArray w Q.L (bs ++ tail)
        bs.length ≤ (612+3*(10+2*(a+7)))*Nat.clog 2 n ∧
          decoded.1 = A ∧
          Frame.read r L (frameWidth n) stack.length decoded.2 = some (stack,tail) := by
  intro n Q r L σ E p f τ D i stack h x k hk tail w A bs decoded
  obtain ⟨hf,hlen⟩ := stack_widths q hq T a hu hn
  obtain ⟨M,hM,hchain⟩ := h.chain hc hf
  have hs : stack.length ≤ Q.m+1 := by rw [h.depth]; exact (E.level i).isLt
  have hbits : (Frame.bits (frameWidth n) stack).length ≤ 612*Nat.clog 2 n :=
    hchain.length.trans ((Nat.add_le_add_right (Nat.mul_le_mul_left _ hs) _).trans
      (hlen M (hM.trans hw)))
  obtain ⟨hsize,hread⟩ := live_stamps q T a hn hv σ x k hk
    (Frame.bits (frameWidth n) stack ++ tail)
  have hd : decoded = (A,Frame.bits (frameWidth n) stack ++ tail) := by
    unfold decoded bs
    rw [List.append_assoc]
    exact hread
  rw [hd]
  refine ⟨?_,rfl,hchain.read tail⟩
  unfold bs
  rw [List.length_append,add_mul,add_comm]
  exact Nat.add_le_add hbits hsize

end PathPrinting.Forest
