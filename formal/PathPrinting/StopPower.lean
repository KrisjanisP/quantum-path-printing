module

public import PathPrinting.StopMachine
public import PathPrinting.StopSuccess
public import PathPrinting.FlatJoint

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

open SimpleGraph Terminal
variable {V : Type} [Fintype V] {G : SimpleGraph V} {s t : V} {a K M : ℕ}
  {hr : G.Reachable s t} {c : V → ℕ} {R : ScaleMachine V a}

def scaleLoad (R : ScaleMachine V a) (K M : ℕ) :=
  let n := Fintype.card V
  R.load (Scribe.counter n K,loadBudget n K M)

def scaleRun (R : ScaleMachine V a) (K M : ℕ) :=
  Flat.observe R.next (limit (Fintype.card V) a K M) (scaleLoad R K M)

theorem ScaleCompiled.implements (h : ScaleCompiled R hr c)
    (hk : K ≤ Fintype.card V) (hm : M ≤ 2*(Fintype.card V)^2) :
    let n := Fintype.card V
    Flat.Implements R.next (scaleLoad R K M) (stopped hr a c K M)
      (powerCutoff n K M) (startup n a) := by
  have he := h (Scribe.counter (Fintype.card V) K) (loadBudget (Fintype.card V) K M)
  rw [Scribe.counter_val hk,loadBudget_val hk hm] at he
  exact he

theorem ScaleCompiled.law (h : ScaleCompiled R hr c)
    (hk : K ≤ Fintype.card V) (hm : M ≤ 2*(Fintype.card V)^2) :
    let n := Fintype.card V
    Flat.Safe R.next (limit n a K M) (scaleLoad R K M) (powerCutoff n K M) ∧
      (scaleRun R K M).send Prod.fst = stopped hr a c K M ∧
      ∀ z ∈ (scaleRun R K M).support,
        z.2 ≤ powerCutoff n K M ∧ z.1.2 ≤ 5*z.2 + startup n a ∧ z.1.1.2.length ≤ z.1.2 := by
  have hi := h.implements hk hm
  obtain ⟨he,hc⟩ := hi.observed le_rfl
  exact ⟨(hi.run_eq _ le_rfl).1,he,fun z hz => (hc z hz).2⟩

/-- K is held in the same bit vector as the table control. The scale
guard inspects it before the first root test. The supplied volume
bound here affects the global bill cutoff only. -/
theorem scale_guard_power (hG : G.IsAcyclic) (hr : G.Reachable s t) (hne : s ≠ t)
    (c : V → ℕ) (hc : ∀ v, 1 ≤ c v) (hp : ∀ v, ports G v ≤ c v)
    (hw : ∑ v, c v ≤ 2*(Fintype.card V)^2)
    (a : ℕ) (ha : a+22 ≤ Nat.clog 2 (Fintype.card V)) :
    let n := Fintype.card V
    let price := powerRate n * Real.sqrt ((G.dist s t:ℝ)*volume G s c)
    ∃ (r : Dispatch V a) (e : ScaleKey V a), r.Realizes hr c ∧
      ScaleCompiled (r.withScale e) hr c ∧
      ∀ K M, K ≤ n → M ≤ 2*n^2 →
        let R := r.withScale e
        Flat.Safe R.next (limit n a K M) (scaleLoad R K M) (powerCutoff n K M) ∧
        (scaleRun R K M).Bound (powerCutoff n K M) ∧
        (G.dist s t ≤ K → volume G s c ≤ M →
          (scaleRun R K M).Meets (Flat.OnTime (Printed G s t) price (startup n a))
            price (1/(n:ℝ)^a)) := by
  obtain ⟨r,e,h,hR⟩ := scale_machine hr a c (vertices_two hne) ha
  refine ⟨r,e,h,hR,fun K M hk hm => ⟨(hR.law hk hm).1,
    fun z hz => ((hR.law hk hm).2.2 z hz).1,fun hK hM => ?_⟩⟩
  exact ((hR.implements hk hm).joint_iff le_rfl).mpr
    (stopped_power hG hr hne c hc hp hw a ha hK hM)

end PathPrinting.Forest
