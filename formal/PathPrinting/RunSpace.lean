module

public import PathPrinting.LiveStack
public import PathPrinting.ExecutionLog

@[expose] public section
noncomputable section

namespace PathPrinting.Forest

open SimpleGraph Hash Direction CutPlan

variable {V : Type} [Fintype V] {G : SimpleGraph V} {s t : V} {c : V → ℕ}

theorem run_space (q : G.Walk s t) (hq : q.IsPath) (T a : ℕ)
    (hu : T ≤ 8*q.length) (hn : a+17 ≤ Nat.clog 2 (Fintype.card V))
    (hc : ∀ v, 1 ≤ c v) (hw : ∑ v, c v ≤ 2*(Fintype.card V)^2)
    (hv : (scheme q T a).Valid) :
    let n := Fintype.card V
    let Q := scheme q T a
    let r := width n
    let L := SeedWalk.trials (confidence n a)
    ∀ {σ : Q.Seeds} {f : V ↪ Bits r} {τ : Fin L → Seed r} {R : Answers V r L},
      R.Correct σ f c τ → Q.rootOK σ → Q.Safe σ → Q.h Q.m = 1 →
      Q.Tagged σ f c τ →
      ∀ {B write b m out ts},
        (R.calls σ f).Guarded B write (Q.start r L) 0 b m out ts →
        ∀ tail,
          let w := 3*baseLog n
          let bs := putArray w b.stamps ++ Frame.bits (frameWidth n) b.frames
          let decoded := getArray w Q.L (bs ++ tail)
          b.frames.length ≤ Q.m ∧
            bs.length ≤ (612+3*(10+2*(a+7)))*Nat.clog 2 n ∧
            decoded.1 = b.stamps ∧
            Frame.read r L (frameWidth n) b.frames.length decoded.2 = some (b.frames,tail) := by
  intro n Q r L σ f τ R hR hr hs hm ht B write b m out ts h tail w bs decoded
  obtain ⟨hal, hd, j, p, D, _, _, _, _, _, hlive⟩ :=
    hR.archive hv hr hs hm hc ht h
  have ha : b.stamps = Q.stamps σ b.pin b.frames.length := hal
  refine ⟨hd, ?_⟩
  rcases hlive with hnil | ⟨i, hl, _⟩
  · obtain ⟨hsize, hread⟩ := live_stamps q T a hn hv σ b.pin b.frames.length hd tail
    have hdec : decoded = (b.stamps, tail) := by
      simp only [decoded, bs, hnil, Frame.bits, List.flatMap_nil, List.append_nil]
      rw [ha]
      exact hread
    rw [hdec]
    refine ⟨?_, rfl, ?_⟩
    · simp only [bs, hnil, Frame.bits, List.flatMap_nil, List.append_nil, ha]
      calc
        (putArray w (Q.stamps σ b.pin [].length)).length ≤
            3*(10+2*(a+7))*Nat.clog 2 n := by simpa [hnil] using hsize
        _ ≤ (612+3*(10+2*(a+7)))*Nat.clog 2 n := by nlinarith
    · simp [hnil, Frame.read]
  · have hh := stack_image (I := Fin ((R.calls σ f).logRows (Q.start r L) b ts).length)
      q hq T a hu hn hc hw hv hl b.pin b.frames.length hd tail
    simpa [bs, decoded, ha] using hh

end PathPrinting.Forest
