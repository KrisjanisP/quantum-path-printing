module

public import PathPrinting.TableShape

@[expose] public section
noncomputable section
namespace PathPrinting.Balls.Table

variable {V : Type} [LinearOrder V]

def minimize (cost : V → ℕ × ℕ) : List V → Option (V × ℕ) × ℕ
  | [] => (none, 0)
  | x :: xs =>
    let tail := minimize cost xs
    let cx := cost x
    (match tail.1 with
      | none => some (x, cx.1)
      | some (y, cy) =>
        if cx.1 < cy ∨ (cx.1 = cy ∧ x ≤ y) then some (x, cx.1)
        else some (y, cy), tail.2 + cx.2 + 1)

theorem minimize_spec (cost : V → ℕ × ℕ) (l : List V) (hl : l ≠ []) :
    ∃ z, (minimize cost l).1 = some (z, (cost z).1) ∧ z ∈ l ∧
      ∀ v ∈ l, (cost z).1 ≤ (cost v).1 ∧
        ((cost z).1 = (cost v).1 → z ≤ v) := by
  induction l with
  | nil => contradiction
  | cons x xs ih =>
    by_cases h : xs = []
    · subst xs
      refine ⟨x, by simp [minimize], by simp, ?_⟩
      simp
    · obtain ⟨y, hy, hym, hbest⟩ := ih h
      have hx := hbest y hym
      by_cases choose : (cost x).1 < (cost y).1 ∨
          ((cost x).1 = (cost y).1 ∧ x ≤ y)
      · refine ⟨x, ?_, by simp, ?_⟩
        · simp [minimize, hy, choose]
        · intro v hv
          rcases List.mem_cons.mp hv with rfl | hv
          · exact ⟨le_rfl, fun _ => le_rfl⟩
          · have hv' := hbest v hv
            constructor
            · rcases choose with hxy | ⟨hxy, _⟩
              · exact (Nat.le_of_lt hxy).trans hv'.1
              · exact hxy.le.trans hv'.1
            · intro he
              rcases choose with hxy | ⟨hxy, horder⟩
              · omega
              · exact horder.trans (hv'.2 (by omega))
      · refine ⟨y, ?_, by simp [hym], ?_⟩
        · simp [minimize, hy, choose]
        · intro v hv
          rcases List.mem_cons.mp hv with rfl | hv
          · constructor
            · omega
            · intro he
              have : ¬ v ≤ y := by
                intro hxy
                exact choose (Or.inr ⟨he.symm, hxy⟩)
              exact le_of_not_ge this
          · exact hbest v hv

theorem minimize_best (Z : Finset V) (hz : Z.Nonempty) (cost : V → ℕ × ℕ) :
    (minimize cost (Z.sort (· ≤ ·))).1 =
      some (let z := best Z hz (fun v => (cost v).1); (z, (cost z).1)) := by
  have hl : Z.sort (· ≤ ·) ≠ [] := by
    obtain ⟨v, hv⟩ := hz
    intro h
    have : v ∈ Z.sort (· ≤ ·) := by simpa using hv
    simp [h] at this
  obtain ⟨z, he, hm, hs⟩ := minimize_spec cost _ hl
  have hzmem : z ∈ Z := by simpa using hm
  have hb := best_spec Z hz (fun v => (cost v).1)
  have hbmem : best Z hz (fun v => (cost v).1) ∈ Z.sort (· ≤ ·) := by
    simpa using hb.1
  have hle := hs _ hbmem
  have hinf : Z.inf' hz (fun v => (cost v).1) ≤ (cost z).1 :=
    Finset.inf'_le _ hzmem
  have eqcost : (cost z).1 = (cost (best Z hz (fun v => (cost v).1))).1 := by
    rw [hb.2]
    exact le_antisymm (by simpa [hb.2] using hle.1) hinf
  have hzle : z ≤ best Z hz (fun v => (cost v).1) := hle.2 eqcost
  have hble : best Z hz (fun v => (cost v).1) ≤ z := by
    apply Finset.min'_le
    exact Finset.mem_filter.mpr ⟨hzmem, by simpa only using eqcost.trans hb.2⟩
  have : z = best Z hz (fun v => (cost v).1) := le_antisymm hzle hble
  simpa [this] using he

theorem minimize_bound (cost : V → ℕ × ℕ) (l : List V) {b : ℕ}
    (hc : ∀ v, (cost v).2 ≤ b) :
    (minimize cost l).2 ≤ l.length * (b+1) := by
  induction l with
  | nil => simp [minimize]
  | cons x xs ih =>
    simp only [minimize, List.length_cons, Nat.succ_mul]
    have := hc x
    omega

end PathPrinting.Balls.Table
