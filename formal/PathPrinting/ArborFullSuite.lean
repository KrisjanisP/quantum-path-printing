module

public import PathPrinting.ArborFullPulse

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor
open Physical

variable {n D : ℕ} {s t : Fin n} {α : ℝ} {hn : 2^(⌈α⌉₊+22) ≤ n}
    {hne : s ≠ t} {hD : D ≤ population n}

/-- In both access specializations and on reciprocal slots, the local
rotation and sign controls are generated from the encoded line. -/
structure ReflectedSuite (hn : 2^(⌈α⌉₊+22) ≤ n) (R : Rig s t (precision α hn) D)
    (hne : s ≠ t) (hD : D ≤ population n) : Prop where
  base : ProtectedSuite hn R hne hD
  rooms : ∀ {X : Type} (J : Line n ⌈α⌉₊ X) (h : J.Ready),
    Nat.clog 2 D + Ingress.cells (J.decode D (Fin.pos s) (precision α hn) h).panel ≤ 27*digits n ∧
      (J.front (Nat.clog 2 D) (Line.positive (precision α hn))).span ≤ 27*digits n ∧
      J.width ≤ 33*digits n ∧ J.stages ≤ 32*digits n
  slots : ∀ {G : SimpleGraph (Fin n)}, G.IsAcyclic →
    ∀ (hr : G.Reachable s t), (∀ v, ports G v ≤ D) → ∀ P : Ports G (Nat.clog 2 D),
      Reflected R hr hne hD (slotPrice n D) (1/(n:ℝ)^α)
        (Ingress.slots (naming n) _) (P.raw (indexLabel (naming n)))
  list : ∀ {G : SimpleGraph (Fin n)}, G.IsAcyclic →
    ∀ (hr : G.Reachable s t), (∀ v, ports G v ≤ D) → ∀ L : Lists G (Nat.clog 2 D),
      Reflected R hr hne hD
        (fun j => logPrice n * Real.sqrt (2*(D:ℝ)) * Real.sqrt ((n:ℝ)*j)) (1/(n:ℝ)^α)
        (Ingress.neighbors (naming n) _) (L.raw (indexLabel (naming n)))
  matrix : ∀ h : D = population n, ∀ {G : SimpleGraph (Fin n)}, G.IsAcyclic →
    ∀ (hr : G.Reachable s t),
      Reflected (h ▸ R : Rig s t (precision α hn) (population n)) hr hne le_rfl
        (fun j => logPrice n * Real.sqrt 2 * n * Real.sqrt j) (1/(n:ℝ)^α)
        (Ingress.bits (naming n) s) (matrixRaw G)

theorem ProtectedSuite.reflect {R : Rig s t (precision α hn) D} (v : ProtectedSuite hn R hne hD) :
    ReflectedSuite hn R hne hD := by
  refine ⟨v,fun J h => ⟨J.live_size hD (Fin.pos s) (precision α hn) h,
    J.span_le hD (precision α hn) h _,(J.budget (precision α hn) h).2.2.2⟩,
    fun hG hr hp P => (v.slots hG hr hp P).reflect,
    fun hG hr hp L => (v.list hG hr hp L).reflect,?_⟩
  intro h G hG hr
  subst D
  exact (v.matrix rfl hG hr).reflect

theorem reflected_program (α : ℝ) (hn : 2^(⌈α⌉₊+22) ≤ n) (hne : s ≠ t)
    (hd : 0 < D) (hD : D ≤ population n) :
    ∃ R : Rig s t (precision α hn) D, ReflectedSuite hn R hne hD := by
  obtain ⟨R,v⟩ := screened_program α hn hne hd hD
  exact ⟨R,v.reflect⟩

end PathPrinting.Forest.Arbor
