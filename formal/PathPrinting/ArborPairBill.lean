module

public import PathPrinting.ArborWeave

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor
open Physical

variable {n a D l m : ℕ}

/-- Only the length of the local query script may change. In particular
the number of arithmetic writes, controller requests and basic operations
belongs to the very same execution. -/
structure Align (m : ℕ) (u v : Columns) : Prop where
  scripts : Reader.Within m u.1.1.1.1 v.1.1.1.1
  other : v.1.1.1.2 = u.1.1.1.2
  pulse : v.1.1.2 = u.1.1.2
  requests : v.1.2 = u.1.2
  writes : v.2 = u.2

theorem Align.add {u v u' v' : Columns} (h : Align m u v) (k : Align m u' v') :
    Align m (u+u') (v+v') :=
  ⟨h.scripts.add k.scripts,congrArg₂ (·+·) h.other k.other,
    congrArg₂ Nat.add h.pulse k.pulse,congrArg₂ Nat.add h.requests k.requests,
    congrArg₂ Nat.add h.writes k.writes⟩

def stretch (m : ℕ) (Q : Tariff) : Tariff := {Q with localOp := Q.localOp*m}

theorem Align.cost {u v : Columns} (h : Align m u v) (hm : 1 ≤ m)
    (x : Option Bool × List (Fin n)) (a : ℕ) (Q : Tariff) (request : ℕ) :
    Receipt.cost a Q request (x,v) ≤ Receipt.cost a (stretch m Q) request (x,u) := by
  have hl := Nat.add_le_add h.scripts.2 (Nat.le_mul_of_pos_left u.1.1.1.2.1.2 hm)
  rw [← Nat.mul_add] at hl
  have hb := Nat.mul_le_mul_left Q.localOp hl
  rw [← Nat.mul_assoc] at hb
  simp only [Receipt.cost,Report.cost,Book.total,Receipt.report,Report.journal,
    stretch,h.scripts.1,h.other,h.pulse,h.requests,h.writes]
  omega

def Receipt.Detailed (a D l : ℕ) (time : ℝ) (z : Receipt n) (m : ℕ := spread n D l) : Prop :=
  (z.report.journal.2.1.1:ℝ) ≤ ((6*(l+1):ℕ):ℝ)*time ∧
  (z.report.journal.2.1.2:ℝ) ≤
    ((m*(12*(l+1)+4+extraGates n D*(6*(l+1))):ℕ):ℝ)*time ∧
  ∀ Q request, (z.cost a Q request:ℝ) ≤
    (multiplier (digits n) l (loading n D (stretch m Q))
      (pencil (digits n)) request:ℝ)*time + startup (population n) a request

theorem Align.detail_at {m : ℕ} {u v : Columns} {x : Option Bool × List (Fin n)} {time : ℝ}
    (h : Align m u v) (hm : 1 ≤ m) (hr : Receipt.Routed a D l time (x,u)) :
    Receipt.Detailed a D l time (x,v) m := by
  refine ⟨?_,?_,fun Q request =>
    (Nat.cast_le.mpr (h.cost hm x a Q request)).trans (hr.2.2 _ _)⟩
  · change (v.1.1.1.1.1:ℝ) ≤ _
    rw [h.scripts.1]
    exact hr.1
  · have hl : (v.1.1.1.1.2:ℝ) ≤ ((m*u.1.1.1.1.2:ℕ):ℝ) :=
      Nat.cast_le.mpr h.scripts.2
    apply hl.trans
    rw [Nat.cast_mul,Nat.cast_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left hr.2.1 (by positivity)

theorem Align.detail {u v : Columns} {x : Option Bool × List (Fin n)} {time : ℝ}
    (h : Align (spread n D l) u v) (hr : Receipt.Routed a D l time (x,u)) :
    Receipt.Detailed a D l time (x,v) :=
  h.detail_at (spread_pos n D l) hr

abbrev Twin (n : ℕ) := (Option Bool × List (Fin n)) × Columns × Columns
def Twin.left (z : Twin n) : Receipt n := (z.1,z.2.1)
def Twin.right (z : Twin n) : Receipt n := (z.1,z.2.2)

/-- The two books are proof observations. They never enter a transition. -/
def Coupled (m : ℕ) (p q : Paid (Receipt n)) : Prop :=
  ∃ t : Paid (Twin n), t.send Twin.left = p ∧ t.send Twin.right = q ∧
    ∀ y ∈ t.support, Align m y.1.2.1 y.1.2.2

end PathPrinting.Forest.Arbor
