module

public import PathPrinting.OrientPath

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph

structure Slip where
  len : ℕ
  left : Bool
  right : Bool

variable {V : Type} {D : SimpleGraph V} {x y : V} {e f k : D.edgeSet}

def ValidSlip (D : SimpleGraph V) (x y : V) (e f : D.edgeSet) (r : Slip) :=
  ∃ q : D.Walk x y, q.length = r.len ∧
    (r.left = true ↔ e.val ∈ q.edges) ∧ (r.right = true ↔ f.val ∈ q.edges)

def Checked (D : SimpleGraph V) (x y : V) (e f k : D.edgeSet) (s : Option Slip) :=
  (∀ r, s = some r → ValidSlip D x y e f r) ∧
    (¬ OnOptimum D x y k → ∃ r, s = some r ∧ r.len = D.dist x y)

def shorter : Option Slip → Option Slip → Option Slip
  | none, b => b
  | a, none => a
  | some a, some b => if a.len ≤ b.len then some a else some b

theorem shorter_optimal {a b : Option Slip}
    (ha : Checked D x y e f e a) (hb : Checked D x y e f f b)
    (hn : ¬ OnOptimum D x y e ∨ ¬ OnOptimum D x y f) :
    ∃ r, shorter a b = some r ∧ ValidSlip D x y e f r ∧ r.len = D.dist x y := by
  have opt : (∃ r, a = some r ∧ r.len = D.dist x y) ∨
      (∃ r, b = some r ∧ r.len = D.dist x y) := by
    rcases hn with h | h
    · exact Or.inl (ha.2 h)
    · exact Or.inr (hb.2 h)
  cases a with
  | none =>
    rcases opt with ⟨r, h, _⟩ | ⟨r, h, hr⟩
    · cases h
    · exact ⟨r, by simpa [shorter] using h, hb.1 r h, hr⟩
  | some a =>
    cases b with
    | none =>
      rcases opt with ⟨r, h, hr⟩ | ⟨r, h, _⟩
      · cases h
        exact ⟨a, rfl, ha.1 a rfl, hr⟩
      · cases h
    | some b =>
      have hla : D.dist x y ≤ a.len := by
        obtain ⟨q, hq, _, _⟩ := ha.1 a rfl
        simpa [hq] using D.dist_le q
      have hlb : D.dist x y ≤ b.len := by
        obtain ⟨q, hq, _, _⟩ := hb.1 b rfl
        simpa [hq] using D.dist_le q
      have ho : a.len = D.dist x y ∨ b.len = D.dist x y := by
        rcases opt with ⟨r, h, hr⟩ | ⟨r, h, hr⟩
        · cases h; exact Or.inl hr
        · cases h; exact Or.inr hr
      by_cases h : a.len ≤ b.len
      · exact ⟨a, by simp [shorter, h], ha.1 a rfl, by omega⟩
      · exact ⟨b, by simp [shorter, h], hb.1 b rfl, by omega⟩

end PathPrinting.Electrical
