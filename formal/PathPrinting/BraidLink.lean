module

public import PathPrinting.BraidVertex
public import PathPrinting.BraidTrip
public import PathPrinting.BraidGate

@[expose] public section
namespace PathPrinting.Hidden.Braid.Setup
open Rail
variable {n r q m : ℕ} (c : Setup r q m)

theorem next_adj {u v : Cell r} (hu : u.2 < q+1) (hv : v.2 < q+1) (h : Next u v) :
    (Rail.graph (n := n) c.x).Adj (c.place u hu) (c.place v hv) := by
  have forward (i : Lane r) (j k : ℕ) (hj : j < q+1) (hk : k < q+1) (he : j+1 = k) :
      (Rail.graph (n := n) c.x).Adj (c.place (i,j) hj) (c.place (i,k) hk) := by
    subst k
    exact spot_adj c.x (home c.hr) i.1 i.2 ⟨j,by omega⟩
  rcases u with ⟨i,j⟩
  rcases v with ⟨k,l⟩
  change i = k ∧ (j+1 = l ∨ l+1 = j) at h
  obtain ⟨rfl,h|h⟩ := h
  · exact forward i j l hu hv h
  · exact (forward i l j hv hu h).symm

theorem carry_dock (p : Pick r m) (s : Bool) (i : Parity.Row r) :
    c.carry (n := n) p (rail i (endAt q s) 0) = rail ((c.heap p.1 s).row i) (endAt q s) 0 := by
  have h (k : Parity.Row r) : rail (n := n) k (endAt q s) 0 = c.place (c.pin s k) (c.pin_lt s k) :=
    c.pin_spec s k
  rw [h i,h ((c.heap p.1 s).row i),c.carry_place]
  simp only [c.shift_pin]

theorem dock_adj (p : Pick r m) (s : Bool) (i : Parity.Row r) :
    (Rail.graph (n := n) c.x).Adj (c.carry p (hub s (leaf i))) (c.carry p (rail i (endAt q s) 0)) := by
  rw [c.carry_dock]
  change (Rail.graph c.x).Adj (hub s ((c.heap p.1 s).node (leaf i))) _
  rw [(c.heap p.1 s).leaves]
  exact Rail.adj.mpr (.inl (.dock _ _))

theorem fork_adj (p : Pick r m) (s : Bool) (i j : Fin (4*r)) (hj : 2 ≤ j.val)
    (he : j.val/2 = i.val) :
    (Rail.graph (n := n) c.x).Adj (c.carry p (hub s i)) (c.carry p (hub s j)) := by
  obtain ⟨h₁,h₂⟩ := (c.heap p.1 s).fork i j hj he
  exact Rail.adj.mpr (.inl (.fork _ _ _ h₁ h₂))

end PathPrinting.Hidden.Braid.Setup
