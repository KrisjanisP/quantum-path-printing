module

public import PathPrinting.BraidHeap
public import PathPrinting.BraidKey
public import PathPrinting.BraidPair
public import PathPrinting.BraidArm

@[expose] public section
noncomputable section
namespace PathPrinting.Hidden.Braid
open Kind
variable {r q m : ℕ}

/-- Fixed forest, distinguished row and heap symmetries. All picks
operate on labellings of this same abstract forest. -/
structure Setup (r q m : ℕ) where
  hr : 0 < r
  e : ℕ
  span : q+1 = size m e
  sh : ∀ j : Fin r, Shuffle hr j
  x : Parity.Board r q 1
  full : Parity.Full x (home hr)

def chooseArm (a : Arms r) (s : Bool) : Fin r := if s then a.2 else a.1
def target (a : Arms r) (s : Bool) : Parity.Row r := (true,chooseArm a s)

theorem target_ne (hr : 0 < r) (a : Arms r) (s : Bool) : target a s ≠ home hr := by
  simp [target,home]

def Active (hr : 0 < r) (a : Arms r) (l : Lane r) := ∃ t, lane hr a t = l

theorem quiet {hr : 0 < r} {a : Arms r} {s : Bool} {i : Parity.Row r}
    (hi : i ≠ home hr) (hj : i ≠ target a s) : ¬ Active hr a (s,i) := by
  rintro ⟨t,h⟩
  cases t <;> cases s <;> simp [lane,target,chooseArm] at h hj <;> grind

theorem unused (hr : 0 < r) (a : Arms r) : ¬ Active hr a (true,home hr) := by
  rintro ⟨t,h⟩
  cases t <;> simp [lane,home] at h

namespace Setup
variable (c : Setup r q m)

def heap (a : Arms r) (s : Bool) := c.sh (chooseArm a s)

theorem to_target (a : Arms r) (s : Bool) :
    (c.heap a s).row (home c.hr) = target a s := (c.heap a s).select

theorem to_home (a : Arms r) (s : Bool) :
    (c.heap a s).row (target a s) = home c.hr := by
  rw [← c.to_target, (c.heap a s).row_twice]

/-- Carry an unselected arm along with its leaf. The free track of
the distinguished row has no leaf and stays fixed. -/
def idle (a : Arms r) (l : Lane r) : Lane r :=
  if l.2 = home c.hr then l else (l.1,(c.heap a l.1).row l.2)

theorem idle_spec (a : Arms r) (l : Lane r) (h : ¬ Active c.hr a l) :
    ¬ Active c.hr a (c.idle a l) ∧ c.idle a (c.idle a l) = l := by
  rcases l with ⟨s,i⟩
  by_cases hi : i = home c.hr
  · simp [idle,hi] at h ⊢
    exact h
  have hj : i ≠ target a s := by
    intro he
    apply h
    cases s
    · exact ⟨west,by rw [he]; rfl⟩
    · exact ⟨east,by rw [he]; rfl⟩
  have hk : (c.heap a s).row i ≠ home c.hr := by
    rw [← c.to_home a s]
    exact (c.heap a s).row.injective.ne hj
  have hl : (c.heap a s).row i ≠ target a s := by
    rw [← c.to_target]
    exact (c.heap a s).row.injective.ne hi
  have ha : c.idle a (s,i) = (s,(c.heap a s).row i) := by simp [idle,hi]
  rw [ha]
  exact ⟨quiet hk hl,by simp [idle,hk]; exact (c.heap a s).row_twice i⟩

open Classical in
def shift (p : Pick r m) (l : Lane r) (j : ℕ) : Cell r :=
  if h : Active c.hr p.1 l then encode c.hr p.1 (move c.e p.2 h.choose j)
  else (c.idle p.1 l,j)

theorem shift_lane (p : Pick r m) (t : Kind) (j : ℕ) :
    c.shift p (lane c.hr p.1 t) j = encode c.hr p.1 (move c.e p.2 t j) := by
  have h : Active c.hr p.1 (lane c.hr p.1 t) := ⟨t,rfl⟩
  rw [shift,dite_eq_left h,lane_inj _ _ h.choose_spec]

theorem shift_idle (p : Pick r m) (l : Lane r) (j : ℕ) (h : ¬ Active c.hr p.1 l) :
    c.shift p l j = (c.idle p.1 l,j) := by rw [shift,dite_eq_right h]

theorem shift_lt (p : Pick r m) (l : Lane r) (j : ℕ) (hj : j < q+1) :
    (c.shift p l j).2 < q+1 := by
  by_cases h : Active c.hr p.1 l
  · obtain ⟨t,rfl⟩ := h
    rw [c.shift_lane,c.span]
    exact move_lt c.e p.2 t (c.span ▸ hj)
  · rw [c.shift_idle _ _ _ h]
    exact hj

theorem shift_back (p : Pick r m) (l : Lane r) (j : ℕ) (hj : j < q+1) :
    c.shift (inverse p) (c.shift p l j).1 (c.shift p l j).2 = (l,j) := by
  by_cases h : Active c.hr p.1 l
  · obtain ⟨t,rfl⟩ := h
    rw [c.shift_lane]
    simp only [encode,inverse,c.shift_lane,move_back c.e p.2 t (c.span ▸ hj)]
  · obtain ⟨h₁,h₂⟩ := c.idle_spec p.1 l h
    rw [c.shift_idle _ _ _ h,c.shift_idle (inverse p) _ _ h₁]
    exact Prod.ext h₂ rfl

end Setup
end PathPrinting.Hidden.Braid
