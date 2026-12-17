module

public import PathPrinting.StreamSpace

@[expose] public section
noncomputable section
namespace PathPrinting

theorem Paid.meets_send_iff {A B : Type} (p : Paid A) (f : A → B)
    (P : B → Prop) (t δ : ℝ) :
    Meets (p.send f) P t δ ↔ Meets p (fun x => P (f x)) t δ := by
  unfold Meets send Confidence.miss
  rw [PMF.toOuterMeasure_map_apply]
  rfl

namespace Forest

open SimpleGraph Terminal
variable {V : Type} [Fintype V] {G : SimpleGraph V} {s t : V} {K M : ℕ}

def streamStep (hr : G.Reachable s t) (a : ℕ) (c : V → ℕ) : Scribe V (StreamState V a) :=
  let n := Fintype.card V
  if h : 0 < Nat.clog 2 n then
    let b := tapeLayouts n h
    writerStep (Classical.choice hr) a c (vertexLabels V) b.1 b.2
  else fun _ => Paid.ret (.inl false)

/-- An abort records the actual earlier writes. The stream is an
observation of execution, never part of `StreamState`. -/
def streamProgram (hr : G.Reachable s t) (a : ℕ) (c : V → ℕ) (K M : ℕ) :=
  let n := Fintype.card V
  (streamStep hr a c).limited (streamFuel n) none (powerCutoff n K M)

theorem stream_eq (hr : G.Reachable s t) (a : ℕ) (c : V → ℕ) (K M : ℕ)
    (ha : a+22 ≤ Nat.clog 2 (Fintype.card V)) :
    (streamProgram hr a c K M).send Scribe.visible = onlineProgram hr a c K M := by
  have hn : 0 < Nat.clog 2 (Fintype.card V) := by omega
  simp only [streamProgram,streamStep,onlineProgram,dite_eq_left hn]
  exact Scribe.visible_eq (writer_eq (Classical.choice hr) a c _ _ _ hr ha) _

def Printed (G : SimpleGraph V) (s t : V) (w : Option Bool × List V) : Prop :=
  w.1 = some true ∧ ∃ p : G.Walk s t, p.IsPath ∧ p.length = G.dist s t ∧ w.2 = p.support

omit [Fintype V] in
theorem printed_iff (G : SimpleGraph V) (s t : V) (w : Option Bool × List V) :
    Printed G s t w ↔ ShortestOutput G s t (Scribe.visible w) := by
  by_cases hw : w.1 = some true <;> simp [Printed,ShortestOutput,Scribe.visible,hw]

theorem stream_transfer (hr : G.Reachable s t) (a : ℕ) (c : V → ℕ) (K M : ℕ)
    (ha : a+22 ≤ Nat.clog 2 (Fintype.card V)) (t₀ δ : ℝ) :
    Paid.Meets (streamProgram hr a c K M) (Printed G s t) t₀ δ ↔
      Paid.Meets (onlineProgram hr a c K M) (ShortestOutput G s t) t₀ δ := by
  rw [← stream_eq hr a c K M ha,Paid.meets_send_iff]
  simp only [funext (fun w => propext (printed_iff G s t w))]

theorem stream_cap (hr : G.Reachable s t) (a : ℕ) (c : V → ℕ) (K M : ℕ) :
    Paid.Bound (streamProgram hr a c K M) (powerCutoff (Fintype.card V) K M) :=
  Scribe.limited_bound _ _ _ _

/-- One append-only controller with logarithmic inter-tick storage,
an all-outcome power cap and a joint distance-sensitive success event.
Scale, single-root and guard calls are paid primitives. -/
theorem stream_power (hG : G.IsAcyclic) (hr : G.Reachable s t) (hne : s ≠ t)
    (c : V → ℕ) (hc : ∀ v, 1 ≤ c v) (hports : ∀ v, ports G v ≤ c v)
    (hw : ∑ v, c v ≤ 2*(Fintype.card V)^2)
    (a : ℕ) (ha : a+22 ≤ Nat.clog 2 (Fintype.card V))
    (hk : G.dist s t ≤ K) (hk' : K ≤ Fintype.card V)
    (hm : volume G s c ≤ M) (hm' : M ≤ 2*(Fintype.card V)^2) :
    let n := Fintype.card V
    let law := streamProgram hr a c K M
    Nonempty (Registers V a K M ↪ (Fin (streamWidth a * Nat.clog 2 n) → Bool)) ∧
      Paid.Bound law (powerCutoff n K M) ∧
      Paid.Meets law (Printed G s t)
        (powerRate n * Real.sqrt ((G.dist s t:ℝ)*volume G s c)) (1/(n:ℝ)^a) := by
  refine ⟨registers_bits (Classical.choice hr) a K M ha hk' hm',stream_cap _ _ _ _ _,?_⟩
  exact (stream_transfer hr a c K M ha _ _).mpr
    (online_power hG hr hne c hc hports hw a ha hk hm).2

end Forest
end PathPrinting
