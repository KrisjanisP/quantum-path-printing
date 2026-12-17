module

public import PathPrinting.GroverApply

@[expose] public section
noncomputable section
namespace PathPrinting.Balls
open Paid

variable {V : Type} [LinearOrder V] {c : V → ℕ} {B : Bank V c} {A r : ℕ}

def Debits {X : Type} (p : Paid X) := ∀ z ∈ p.support, 0 < z.2

theorem Debits.seq {X Y : Type} {p : Paid X} {f : X → Paid Y}
    (h : Debits p) : Debits (p.seq f) := by
  intro z hz
  obtain ⟨a, ha, hb⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
  obtain ⟨b, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hb
  exact Nat.lt_of_lt_of_le (h a ha) (Nat.le_add_right _ _)

omit [LinearOrder V] in
theorem locate_debits (hc : ∀ v, 0 < c v) (hr : 0 < r)
    (B : Bank V c) (v : V) (f : V → Bool) : Debits (locate B r v f) := by
  intro z hz
  obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
  rw [Grover.search, dite_eq_left (hc v)] at ha
  obtain ⟨b, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ha
  dsimp [Grover.reserve]
  positivity

theorem scan_debits (hc : ∀ v, 0 < c v) (hr : 0 < r) (ha : 1 ≤ A)
    (B : Bank V c) (x : V) {R : ℕ} (hR : 0 < R) :
    Debits (scan B r A (fun _ => True) x R) := by
  classical
  cases R with
  | zero => omega
  | succ k =>
    cases k with
    | zero =>
      have hl : Debits (layer (fresh B r) A {x}) := by
        simp only [layer, Finset.sort_singleton, sweep]
        apply Debits.seq
        rw [grow]
        simp only [Finset.card_singleton, Nat.not_lt.mpr ha, ite_false]
        apply Debits.seq
        exact locate_debits hc hr B x _
      simp only [scan, boundedExplore, ite_eq_left ha, Paid.seq, ret, PMF.pure_bind,
        Nat.zero_add, implies_true, ite_true]
      intro z hz
      obtain ⟨a, hmem, he⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
      have h := hl a hmem
      simpa using he ▸ h
    | succ k =>
      simp only [scan, boundedExplore]
      apply Debits.seq
      exact scan_debits hc hr ha B x (R := k+1) (by omega)

theorem node_debits (hc : ∀ v, 0 < c v) (hr : 0 < r) (ha : 1 ≤ A)
    (B : Bank V c) (b : ℕ) (α : ℝ) (serve : Service V) (X Y : Finset V)
    (hx : X.Nonempty) (hy : Y.Nonempty) :
    Debits (nodeSlots B r b A α serve X Y) := by
  classical
  simp only [nodeSlots, dite_eq_left (show X.Nonempty ∧ Y.Nonempty from ⟨hx, hy⟩)]
  apply Debits.seq
  apply scan_debits hc hr ha
  simp [quickRadius, boundaryRadius]

end PathPrinting.Balls
