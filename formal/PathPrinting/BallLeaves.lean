module

public import PathPrinting.BallStream
public import PathPrinting.BallNode

@[expose] public section
noncomputable section
namespace PathPrinting.Balls
open Paid

variable {V : Type} [Fintype V] [LinearOrder V]

theorem localTail_length (G : SimpleGraph V) (A : ℕ) (x y : V) (r : ℕ) :
    (localTail G A x y r).length ≤ r := by
  induction r generalizing y with
  | zero => simp [localTail]
  | succ r ih =>
    rw [localTail]
    split
    · simp
    · split
      · exact (ih _).trans (Nat.le_succ _)
      · dsimp only
        split
        · simp only [List.length_append, List.length_singleton]
          exact Nat.add_le_add_right (ih _) 1
        · simp

omit [Fintype V] in
theorem leafBound_of {ask : Node V} {R : ℕ} (m : ℕ)
    (h : ∀ x y grid k, (Sum.inl grid,k) ∈ (ask {x} {y}).support →
      ∀ l, (getCell grid x y).2 = .inl l → l.length ≤ R) :
    Stream.LeafBound ask m R := by
  intro x y g c hg r hr
  cases m with
  | zero =>
    have h : g = [] := ((by simpa [build, Paid.ret] using hg) : g = [] ∧ c = 0).1
    subst g
    simp [getCell] at hr
    subst r
    simp
  | succ n =>
    rw [build] at hg
    obtain ⟨⟨a,k⟩,ha,hg⟩ := (PMF.mem_support_bind_iff _ _ _).mp hg
    obtain ⟨⟨g',k'⟩,hg',he⟩ := (PMF.mem_support_map_iff _ _ _).mp hg
    have he' : g' = g := congrArg Prod.fst he
    subst g'
    cases a with
    | inl grid =>
      have hgrid : g = grid := ((by simpa [Paid.ret] using hg') :
        g = grid ∧ k' = 0).1
      subst g
      exact h x y grid k ha r hr
    | inr Z =>
      dsimp only at hg'
      split at hg'
      · rename_i hz
        obtain ⟨⟨l,u⟩,hl,hg'⟩ := (PMF.mem_support_bind_iff _ _ _).mp hg'
        obtain ⟨⟨v,w⟩,hv,hg'⟩ := (PMF.mem_support_map_iff _ _ _).mp hg'
        obtain ⟨⟨q,d⟩,hq,heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hv
        have : tabulate {x} {y} (joinCell Z hz l q) = g :=
          (congrArg Prod.fst heq).trans (congrArg Prod.fst hg')
        subst g
        rw [getCell_tabulate _ (by simp) (by simp)] at hr
        simp [joinCell] at hr
      · have : g = [] := ((by simpa [Paid.ret] using hg') : g = [] ∧ k' = 0).1
        subst g
        simp [getCell] at hr
        subst r
        simp

theorem node_leafBound (G : SimpleGraph V) (b A : ℕ) (α : ℝ)
    (serve : Service V) (m : ℕ) :
    Stream.LeafBound (node G b A α serve) m (baseRadius b α) := by
  apply leafBound_of
  intro x y grid k ha r hr
  simp only [node, dite_eq_left (show ({x} : Finset V).Nonempty ∧
    ({y} : Finset V).Nonempty by simp)] at ha
  split at ha
  · have : grid = [] := ((by simpa [Paid.ret] using ha) : grid = [] ∧ k = 0).1
    subst grid
    simp [getCell] at hr
    subst r
    simp
  · split at ha
    · have : grid = baseGrid G A (baseRadius b α) {x} {y} := by
        exact ((by simpa [Paid.ret] using ha) :
          grid = baseGrid G A (baseRadius b α) {x} {y} ∧ k = 0).1
      subst grid
      rw [baseGrid, getCell_tabulate _ (by simp) (by simp)] at hr
      simp only [Sum.inl.injEq] at hr
      subst r
      exact localTail_length G A x y _
    · simp [Paid.send] at ha

end PathPrinting.Balls
