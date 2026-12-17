module

public import PathPrinting.TimedTree
public import PathPrinting.Schedule

@[expose] public section
noncomputable section
namespace PathPrinting.Tree

theorem vector {Ω I A : Type} [Fintype I] [Inhabited A] {q : Menu Ω}
    {f : I → Ω → A} {d : I → Ω → ℕ}
    (h : ∀ i, Tree q (f i) (d i)) :
    Tree q (fun w i => f i w) (fun w => ∑ i, d i w) := by
  classical
  have hs : ∀ s : Finset I,
      Tree q (fun w i => if i ∈ s then f i w else default)
        (fun w => ∑ i ∈ s, d i w) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        simpa using (Tree.pure (q := q) (fun _ : I => (default : A)))
    | @insert i s hi ih =>
        have hh := Tree.bind
          (fun a w j => if j = i then f i w else a j)
          (fun _ w => d i w) ih
          (fun a => (h i).map (fun x j => if j = i then x else a j))
        convert hh using 1
        · funext w j
          by_cases hji : j = i
          · subst j
            simp
          · simp [hji]
        · funext w
          simp [hi, Nat.add_comm]
  simpa using hs Finset.univ

end PathPrinting.Tree
