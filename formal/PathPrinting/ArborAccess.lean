module

public import PathPrinting.ArborPort

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor
open SimpleGraph Physical CutPlan SeedWalk

/-- The tape, clipped levels, and optional single edge to omit at an address. -/
def filterWord {V : Type} [Fintype V] {a : ℕ} (u : Site V a) (d : Extra V a) :
    FilterData V (a+3) u.T :=
  let n := Fintype.card V
  let j := baseLog n
  let depth := (startLog n (a+3) u.T+j-1)/j
  some (u.z.1, fun k =>
    let extra := match d with
      | .unchanged | .skip _ => none
      | .cut (.escape j) => some (lastActive j (u.A k))
      | .cut (.one j) => if k = j then some (u.i+1) else none
      | .cut (.batch D) => if k ∈ D then none else some (u.i+1)
    ⟨min (max (lastActive u.i (u.A k)) (extra.getD 0)) depth,
      Nat.lt_succ_of_le (min_le_right _ _)⟩,
    match d with
    | .skip e => some e
    | _ => none)

/-- At the root all positions use level zero. -/
def rootWord {V : Type} [Fintype V] {a : ℕ} (T : ℕ) (z : Symbol V a) :
    FilterData V (a+3) T :=
  some (z.1, fun _ => 0, none)

variable {V : Type} [Fintype V] {a : ℕ} (b : Setup V) (G : SimpleGraph V)

private theorem view_nil (T : ℕ) (z : Symbol V a) (A : Dates V a) (i : ℕ) :
    view b G T z A i =
      (scheme (.nil : G.Walk b.s b.s) T (a+3)).filterAt (seeds b.e z.1) A i :=
  view_eq {b with t := b.s} (.nil : G.Walk b.s b.s) T z A i

theorem tape_pos (hn : 4 ≤ Nat.clog 2 (Fintype.card V)) :
    0 < Nat.clog 2 (Fintype.card V) := lt_of_lt_of_le (by decide : 0 < 4) hn

variable (hn : 4 ≤ Nat.clog 2 (Fintype.card V))
  (he : b.e = (tapeLayouts (Fintype.card V) (tape_pos hn)).1)

include he

private def wordSource (T : ℕ) (z : Symbol V a) :
    (scheme (.nil : G.Walk b.s b.s) T (a+3)).Source (seeds b.e z.1) :=
  ⟨b.e, z.1, rfl, fun _ => heq_of_eq he⟩

private theorem word_keep_iff (T : ℕ) (z : Symbol V a)
    (L : (scheme (.nil : G.Walk b.s b.s) T (a+3)).Levels)
    (skip : Option (Sym2 V)) (x y : V) :
    FilterData.accept (tape_pos hn) (some (z.1,L,skip) : FilterData V (a+3) T) x y = true ↔
      ¬ (scheme (.nil : G.Walk b.s b.s) T (a+3)).fires (seeds b.e z.1) L s(x,y) ∧
        some s(x,y) ≠ skip := by
  let S := wordSource b G hn he T z
  let M := EdgeMenu.filtered (p := (.nil : G.Walk b.s b.s)) (u := T) (S.policy L skip)
  change FilterData.accept (by omega) M.data x y = true ↔ _
  rw [M.accept]
  exact S.keep_iff L skip x y

theorem filterWord_keeps (u : Site V a) (d : Extra V a) :
    Adapter.Keeps G (field b G u d) (FilterData.accept (tape_pos hn) (filterWord u d)) := by
  intro x y hxy
  let p : G.Walk b.s b.s := .nil
  let Q := scheme p u.T (a+3)
  let σ : Q.Seeds := seeds b.e u.z.1
  have hv (i : ℕ) : view b G u.T u.z u.A i = Q.filterAt σ u.A i := view_nil b G u.T u.z u.A i
  have ha := word_keep_iff b G hn he u.T u.z
  cases d with
  | unchanged =>
    let C := Scene.plain (Q := Q) (σ := σ) (i := u.i) u.A
    change FilterData.accept (by omega) (some (u.z.1,C.levels true,none) :
      FilterData V (a+3) u.T) x y = true ↔ (view b G u.T u.z u.A u.i).Adj x y
    rw [ha, C.adj_iff (p := p) hn true hxy, hv u.i]
    simp
  | skip e =>
    let C := Scene.plain (Q := Q) (σ := σ) (i := u.i) u.A
    change FilterData.accept (by omega) (some (u.z.1,C.levels true,some e) :
      FilterData V (a+3) u.T) x y = true ↔ (field b G u (.skip e)).Adj x y
    rw [ha, C.adj_iff (p := p) hn true hxy]
    simp [field, deleteEdges_adj, hv u.i]
  | cut m =>
    rw [field, deleteEdges_adj, Set.mem_ofPred_eq, checkMark_eq b u m hxy, hv u.i]
    cases m with
    | escape j =>
      let C := Scene.boundary (Q := Q) (σ := σ) (i := u.i) u.A j
      change FilterData.accept (by omega) (some (u.z.1,C.levels true,none) :
        FilterData V (a+3) u.T) x y = true ↔
          (Q.filterAt σ u.A u.i).Adj x y ∧ outside (view b G u.T u.z u.A j) s(x,y) ≠ true
      rw [ha, C.adj_iff (p := p) hn true hxy, hv j]
      simp
    | one j =>
      let C := Scene.single (Q := Q) (σ := σ) (i := u.i) u.A j
      change FilterData.accept (by omega) (some (u.z.1,C.levels true,none) :
        FilterData V (a+3) u.T) x y = true ↔ _
      rw [ha, C.adj_iff (p := p) hn true hxy]
      simp only [true_implies, ne_eq, reduceCtorEq, not_false_eq_true, and_true]
      rfl
    | batch D =>
      let C := Scene.combined (Q := Q) (σ := σ) (i := u.i) u.A D
      change FilterData.accept (by omega) (some (u.z.1,C.levels true,none) :
        FilterData V (a+3) u.T) x y = true ↔ _
      rw [ha, C.adj_iff (p := p) hn true hxy]
      simp only [true_implies, ne_eq, reduceCtorEq, not_false_eq_true, and_true]
      rfl

theorem rootWord_keeps (T : ℕ) (z : Symbol V a) :
    Adapter.Keeps G (roots b G T z) (FilterData.accept (tape_pos hn) (rootWord T z)) := by
  let S := wordSource b G hn he T z
  let M := EdgeMenu.filtered (p := (.nil : G.Walk b.s b.s)) (u := T)
    (S.policy (fun _ => 0) none)
  change Adapter.Keeps G _ (FilterData.accept (by omega) M.data)
  rw [M.accept]
  exact S.root

end PathPrinting.Forest.Arbor
