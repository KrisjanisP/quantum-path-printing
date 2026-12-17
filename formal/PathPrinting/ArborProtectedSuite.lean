module

public import PathPrinting.ArborProtected

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor
open Physical

variable {n D : ℕ} {s t : Fin n} {α : ℝ} {hn : 2^(⌈α⌉₊+22) ≤ n}
    {hne : s ≠ t} {hD : D ≤ population n}

/-- All three conventions use the public arithmetic and station.
The shared filter program is determined by the encoded request fields. -/
structure ProtectedSuite (hn : 2^(⌈α⌉₊+22) ≤ n) (R : Rig s t (precision α hn) D)
    (hne : s ≠ t) (hD : D ≤ population n) : Prop where
  base : Suite hn R hne hD
  panels : ∀ {X : Type} (J : Line n ⌈α⌉₊ X) (h : J.Ready),
    Ingress.cells (J.decode D (Fin.pos s) (precision α hn) h).panel ≤ 27*digits n
  slots : ∀ {G : SimpleGraph (Fin n)}, G.IsAcyclic →
    ∀ (hr : G.Reachable s t), (∀ v, ports G v ≤ D) → ∀ P : Ports G (Nat.clog 2 D),
      Protected R hr hne hD (slotPrice n D) (1/(n:ℝ)^α)
        (Ingress.slots (naming n) _) (P.raw (indexLabel (naming n)))
  list : ∀ {G : SimpleGraph (Fin n)}, G.IsAcyclic →
    ∀ (hr : G.Reachable s t), (∀ v, ports G v ≤ D) → ∀ L : Lists G (Nat.clog 2 D),
      Protected R hr hne hD
        (fun j => logPrice n * Real.sqrt (2*(D:ℝ)) * Real.sqrt ((n:ℝ)*j)) (1/(n:ℝ)^α)
        (Ingress.neighbors (naming n) _) (L.raw (indexLabel (naming n)))
  matrix : ∀ h : D = population n, ∀ {G : SimpleGraph (Fin n)}, G.IsAcyclic →
    ∀ (hr : G.Reachable s t),
      Protected (h ▸ R : Rig s t (precision α hn) (population n)) hr hne le_rfl
        (fun j => logPrice n * Real.sqrt 2 * n * Real.sqrt j) (1/(n:ℝ)^α)
        (Ingress.bits (naming n) s) (matrixRaw G)

theorem Suite.protect {R : Rig s t (precision α hn) D} (v : Suite hn R hne hD) :
    ProtectedSuite hn R hne hD := by
  refine ⟨v,fun J h => J.cells_le hD (Fin.pos s) (precision α hn) h,
    fun hG hr hp P => (v.slots hG hr hp P).protect (Ingress.slots _ _),
    fun hG hr hp L => (v.list hG hr hp L).protect (Ingress.neighbors _ _),?_⟩
  intro h G hG hr
  subst D
  exact (v.matrix rfl hG hr).protect (Ingress.bits _ s)

theorem screened_program (α : ℝ) (hn : 2^(⌈α⌉₊+22) ≤ n) (hne : s ≠ t)
    (hd : 0 < D) (hD : D ≤ population n) :
    ∃ R : Rig s t (precision α hn) D, ProtectedSuite hn R hne hD := by
  obtain ⟨R,v⟩ := assembled_program α hn hne hd hD
  exact ⟨R,v.protect⟩

end PathPrinting.Forest.Arbor
