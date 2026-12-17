module

public import PathPrinting.FlatCompile
public import PathPrinting.FlatJoint

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

open SimpleGraph Terminal
variable {V : Type} [Fintype V] {G : SimpleGraph V} {s t : V} {a K M : ℕ}
  {hr : G.Reachable s t} {c : V → ℕ} {R : PrintMachine V a}

def counted (R : PrintMachine V a) (K M : ℕ) :=
  Flat.observe R.next (limit (Fintype.card V) a K M) (loaded R K M)

theorem Compiled.counted_iff (h : Compiled R hr c)
    (hk : K ≤ Fintype.card V) (hm : M ≤ 2*(Fintype.card V)^2)
    (ok : Option Bool × List V → Prop) (t₀ δ : ℝ) :
    (counted R K M).Meets (Flat.OnTime ok t₀ (startup (Fintype.card V) a)) t₀ δ ↔
      (streamProgram hr a c K M).Meets ok t₀ δ :=
  (h.implements hk hm).joint_iff le_rfl

theorem Compiled.safe (h : Compiled R hr c)
    (hk : K ≤ Fintype.card V) (hm : M ≤ 2*(Fintype.card V)^2) :
    let n := Fintype.card V
    Flat.Safe R.next (limit n a K M) (loaded R K M) (powerCutoff n K M) ∧
      ∀ z ∈ (counted R K M).support,
        (z.1.1,z.2) ∈ (streamProgram hr a c K M).support ∧
        z.2 ≤ powerCutoff n K M ∧ z.1.2 ≤ 5*z.2 + startup n a ∧ z.1.1.2.length ≤ z.1.2 := by
  have hi := h.implements hk hm
  exact ⟨(hi.run_eq _ le_rfl).1,(hi.observed le_rfl).2⟩

/-- Single instructions on one bit register. The timed law observes the
page, actual number of instructions and bill jointly. `next` is a table
for this fixed instance; its evaluation and the realization of a pulse
by physical operations are outside the cost model here. -/
theorem flat_power (hG : G.IsAcyclic) (hr : G.Reachable s t) (hne : s ≠ t)
    (c : V → ℕ) (hc : ∀ v, 1 ≤ c v) (hp : ∀ v, ports G v ≤ c v)
    (hw : ∑ v, c v ≤ 2*(Fintype.card V)^2)
    (a : ℕ) (ha : a+22 ≤ Nat.clog 2 (Fintype.card V)) :
    let n := Fintype.card V
    let price := powerRate n * Real.sqrt ((G.dist s t:ℝ)*volume G s c)
    ∃ R : PrintMachine V a, Compiled R hr c ∧
      ∀ K M, K ≤ n → M ≤ 2*n^2 →
        Flat.Safe R.next (limit n a K M) (loaded R K M) (powerCutoff n K M) ∧
        (counted R K M).Bound (powerCutoff n K M) ∧
        (G.dist s t ≤ K → volume G s c ≤ M →
          (counted R K M).Meets (Flat.OnTime (Printed G s t) price (startup n a))
            price (1/(n:ℝ)^a)) := by
  obtain ⟨R,h⟩ := flat_machine hr a c (vertices_two hne) ha
  refine ⟨R,h,fun K M hk hm => ⟨(h.safe hk hm).1,
    fun z hz => ((h.safe hk hm).2 z hz).2.1,fun hK hM => ?_⟩⟩
  exact (h.counted_iff hk hm _ _ _).mpr (stream_power hG hr hne c hc hp hw a ha hK hk hM hm).2.2

end PathPrinting.Forest
