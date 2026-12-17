module

public import PathPrinting.InspectVisit
public import PathPrinting.InspectHard

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Inspection
open Kruskal SimpleGraph Paid

variable {V : Type} [DecidableEq V] {T D : SimpleGraph V} {a b s t : V}
    {g : Gauge V} {p : T.Walk a b} {n : ℕ} {w ρ : ℕ → V → ℝ}

/-- This part of the certificate is retained for replay. It needs
only the prefix searches, without any answer from a deletion test. -/
structure Along (g : Gauge V) (n : ℕ) (p : T.Walk a b) (w ρ : ℕ → V → ℝ) : Prop where
  simple : p.IsPath
  zero : g.cut 0 = 0
  mono : Monotone g.cut
  top : ∀ e ∈ p.edges, g.key e < g.cut n
  cost : ∀ i v, 0 ≤ w i v
  risk : ∀ i v, 0 ≤ ρ i v
  levels : ∀ j < n, ∀ ⦃x y⦄ (q : T.Walk x y), q.IsSubwalk p →
    (∀ e ∈ q.edges, g.key e < g.cut (j+1)) →
    high g.key (g.cut j) q ≤ g.budget ∧ Pivots g j q (w j x) (ρ j x)

theorem Along.down {j : ℕ} (h : Along g n p w ρ) (hj : j ≤ n)
    {q : T.Walk s t} (hq : q.IsSubwalk p) (ht : ∀ e ∈ q.edges, g.key e < g.cut j) :
    Along g j q w ρ :=
  ⟨Walk.isPath_of_isSubwalk hq h.simple,h.zero,h.mono,ht,h.cost,h.risk,
    fun _ hi _ _ r hr => h.levels _ (hi.trans_le hj) r (hr.trans hq)⟩

theorem Along.nil (h : Along g 0 p w ρ) : p.Nil := by
  apply Walk.edges_eq_nil.mp
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro e he
  exact Nat.not_lt_zero _ (by simpa only [h.zero] using h.top e he)

variable [Fintype V] {ht : T ≤ D}

def Exams (g : Gauge V) (D : SimpleGraph V) (n : ℕ) (p : T.Walk a b)
    (w ρ : ℕ → V → ℝ) : Prop :=
  ∀ j < n, ∀ ⦃x y⦄ (q : T.Walk x y), q.IsSubwalk p →
    (∀ e ∈ q.edges, g.key e < g.cut (j+1)) → Probes g D j q (w j x) (ρ j x)

omit [DecidableEq V] in
theorem Exams.down {j : ℕ} (h : Exams g D n p w ρ) (hj : j ≤ n)
    {q : T.Walk s t} (hq : q.IsSubwalk p) : Exams g D j q w ρ :=
  fun _ hi _ _ r hr => h _ (hi.trans_le hj) r (hr.trans hq)

theorem Gauge.scan_meets {P : Sym2 V → Prop} (ht : T ≤ D) (h : Along g n p w ρ)
    (hex : Exams g D n p w ρ) (hP : ∀ e, Loose D p e → P e) :
    Meets (g.scan n a b) (Report ht P p 0) (g.due w n p) (g.due ρ n p) := by
  induction n generalizing a b with
  | zero =>
    have he := h.simple.nil_iff_eq.mp h.nil
    subst b
    have hp := h.nil.eq_nil
    subst p
    exact ret_meets ⟨0,Counted.nil,rfl⟩ (Gauge.due_nonneg h.cost _ _ _)
      (Gauge.due_nonneg h.risk _ _ _)
  | succ j ih =>
    obtain ⟨hb,hs⟩ := h.levels j j.lt_succ_self p p.isSubwalk_rfl h.top
    have hq := hex j j.lt_succ_self p p.isSubwalk_rfl h.top
    rw [Gauge.scan,Gauge.due_step h.top,Gauge.due_step h.top]
    apply Gauge.row_meets h.mono h.cost h.risk h.simple hb le_rfl hs hq hP
    intro u v q hq ht'
    exact ih (h.down j.le_succ hq ht') (hex.down j.le_succ hq)
      (fun e he => hP _ (he.sub hq))

/-- Either report a removable edge on the chosen route or return
its length and prove that this length is the actual distance in D. -/
def Exact (D : SimpleGraph V) (p : T.Walk a b) : Reply V → Prop
  | .inl e => Loose D p e
  | .inr i => i = p.length ∧ p.length = D.dist a b

theorem Gauge.scan_exact (ht : T ≤ D) (h : Along g n p w ρ) (hex : Exams g D n p w ρ) :
    Meets (g.scan n a b) (Exact D p) (g.due w n p) (g.due ρ n p) := by
  apply (scan_meets ht h hex (P := Loose D p) (fun _ z => z)).weaken _ le_rfl le_rfl
  rintro (e|i) hi
  · exact hi
  obtain ⟨j,hj,hij⟩ := hi
  rw [zero_add] at hij
  subst i
  simpa only [Exact,Walk.length_mapLe] using hj.exact (h.simple.mapLe ht)

end PathPrinting.Blocks.Inspection
