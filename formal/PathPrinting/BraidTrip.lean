module

public import PathPrinting.BraidMap

@[expose] public section
namespace PathPrinting.Hidden.Braid
variable {r q m : ℕ}

def Next (u v : Cell r) : Prop := u.1 = v.1 ∧ (u.2+1 = v.2 ∨ v.2+1 = u.2)

namespace Setup
variable (c : Setup r q m)

theorem shift_step (p : Pick r m) (l : Lane r) (j : ℕ) (hj : j+1 < q+1) :
    Next (c.shift p l j) (c.shift p l (j+1)) ∨
      ∃ t s, ((l,j),(l,j+1)) = removal c.hr c.e p t s ∧
        (c.shift p l j,c.shift p l (j+1)) = insertion c.hr c.e (inverse p) t s := by
  by_cases h : Active c.hr p.1 l
  · obtain ⟨t,rfl⟩ := h
    rw [c.shift_lane,c.shift_lane]
    by_cases hs : ∃ s, j+1 = cut c.e p.2 t s
    · obtain ⟨s,hs⟩ := hs
      have hp : j = cut c.e p.2 t s - 1 := by omega
      refine Or.inr ⟨t,s,?_,?_⟩
      · dsimp only [removal]
        rw [← hp,← hs]
      · have hm := move_seam c.e p.2 t s
        rw [← hp,← hs] at hm
        exact congrArg (fun z => (encode c.hr p.1 z.1,encode c.hr p.1 z.2)) hm
    · have hi := move_interior c.e p.2 t (u := j) (c.span ▸ hj) (fun s he => hs ⟨s,he⟩)
      exact Or.inl ⟨congrArg (lane c.hr p.1) hi.1,hi.2⟩
  · rw [c.shift_idle _ _ _ h,c.shift_idle _ _ _ h]
    exact Or.inl ⟨rfl,Or.inl rfl⟩

end Setup
end PathPrinting.Hidden.Braid
