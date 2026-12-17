module

public import PathPrinting.AdmitSignal
public import PathPrinting.LightData

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Dial
open SimpleGraph GraphFlow Flow Slots MeasureTheory Confidence Forest Balls Schedule

variable {V : Type} [Fintype V]

def examineScore (C : Dial V) (D : SimpleGraph V) (x y : V) (H : ℕ) :
    Option D.edgeSet → Paid ℝ
  | none => Paid.ret 0
  | some e => C.P.shared C.c H C.i (D.deleteEdges {e.val}) x y

def probeRow (C : Dial V) (D : SimpleGraph V) (x y : V) (H : ℕ)
    {n : ℕ} (d : Fin n → Option D.edgeSet) : Paid (ℕ → ℝ) :=
  (Paid.collect n (fun i => C.examineScore D x y H (d i))).send
    (fun z i => if h : i < n then z ⟨i, h⟩ else 0)

def Probed (D : SimpleGraph V) (x y : V) (H ε : ℝ) (n : ℕ)
    (ω : ℕ → Option D.edgeSet) (a : ℕ → ℝ) :=
  ∀ j < n, ∀ e : D.edgeSet, ω j = some e →
    Accurate (D.deleteEdges {e.val}) x y H ε (a j)

variable {G D : SimpleGraph V} {x y : V} {p : D.Walk x y}
  {C : Dial V} {R : Rules} {L H : ℕ} {T : ℝ}

theorem Installed.probe_meets (h : C.Installed G p R L T) (hh : 1 ≤ H)
    (hl : H ≤ L) {n : ℕ} (d : Fin n → Option D.edgeSet) :
    Paid.Meets (C.probeRow D x y H d)
      (Probed D x y H (5*C.P.θ) n (batchStream d)) (n*T) (n*C.P.η) := by
  have hone (i : Fin n) : Paid.Meets (C.examineScore D x y H (d i))
      (fun a => ∀ e : D.edgeSet, d i = some e →
        Accurate (D.deleteEdges {e.val}) x y H (5*C.P.θ) a) T C.P.η := by
    cases hd : d i with
    | none =>
      apply Paid.ret_meets _ h.clock.nonneg h.clock.precision.risk.le
      simp
    | some e =>
      have hr := h.clock.read ((D.deleteEdges_le {e.val}).trans h.sub) hh hl
        (h.inside _ p.start_mem_support) (h.inside _ p.end_mem_support)
      have hr' := hr.weaken (P' := fun a => ∀ e' : D.edgeSet, d i = some e' →
        Accurate (D.deleteEdges {e'.val}) x y H (5*C.P.θ) a) (by
          intro a ha e' he
          have : e' = e := by simpa [hd] using he.symm
          subst e'
          exact ha) le_rfl le_rfl
      simpa [examineScore, hd] using hr'
  apply (Paid.collect_meets h.clock.precision.risk.le
    (fun i => C.examineScore D x y H (d i))
    (fun i a => ∀ e : D.edgeSet, d i = some e →
      Accurate (D.deleteEdges {e.val}) x y H (5*C.P.θ) a) hone).send
  intro z hz j hj e he
  have he' : d ⟨j, hj⟩ = some e := by simpa [batchStream, hj] using he
  simpa [hj] using hz ⟨j, hj⟩ e he'

end PathPrinting.Electrical.Dial
