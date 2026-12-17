module

public import PathPrinting.LongOrder

@[expose] public section
namespace PathPrinting.Hidden

variable {m b n K : ℕ} {u v w : Fin n} {x y : Tape m b}
  {hk : K < n} {hm : 4*m ≤ K}

/-- In positions 0 through K the odd links (1,2), (3,4), ... are
independent of the bits. The even links live in disjoint four-vertex pieces. -/
def oddLink (u v : ℕ) := (u+1)/2 = (v+1)/2

instance (u v : ℕ) : Decidable (oddLink u v) :=
  inferInstanceAs (Decidable ((u+1)/2 = (v+1)/2))

def slot (K : ℕ) (x : Tape m b) (u v : Fin n) : ℕ :=
  if oddLink u.val v.val then (if u.val = K then 0 else b)
  else if h : u.val/4 < m then (x ⟨u.val/4,h⟩).2.val else 0

theorem slot_le (K : ℕ) (x : Tape m b) (u v : Fin n) : slot K x u v ≤ b := by
  unfold slot
  split_ifs <;> omega

theorem graph_adj : (graph hk hm x).Adj u v ↔ u.val ≤ K ∧ v.val ≤ K ∧
    (pos x u.val + 1 = pos x v.val ∨ pos x v.val + 1 = pos x u.val) := by
  simp only [graph,chain_adj,order_val,pos_limit x hm]

theorem even_block (h : (graph hk hm x).Adj u v) (ho : ¬ oddLink u.val v.val) :
    u.val/4 = v.val/4 := by
  have ha := (graph_adj.mp h).2.2
  unfold oddLink at ho
  have := pos_odd x u.val
  have := pos_odd x v.val
  have := pos_block x u.val
  have := pos_block x v.val
  omega

theorem slot_injective (hb : 0 < b) (hv : (graph hk hm x).Adj u v)
    (hw : (graph hk hm x).Adj u w) (he : slot K x u v = slot K x u w) : v = w := by
  have ha := graph_adj.mp hv
  have hd := graph_adj.mp hw
  have h₁ := pos_odd x u.val
  have h₂ := pos_odd x v.val
  have h₃ := pos_odd x w.val
  have h₄ := (pos_limit x hm v.val).mpr ha.2.1
  have h₅ := (pos_limit x hm w.val).mpr hd.2.1
  apply (order (hm.trans hk.le) x).injective
  apply Fin.ext
  rw [order_val,order_val]
  by_cases hu : u.val = K
  · have := pos_tail x (u := u.val) (by omega)
    omega
  · unfold slot oddLink at he
    split_ifs at he <;> omega

def address (m b u i : ℕ) : Option (Site m b) :=
  if h : u/4 < m ∧ i < b then some (⟨u/4,h.1⟩,⟨i,h.2⟩) else none

private theorem occupied (i : Fin m) (x y : Tape m b)
    (h : peek x (i,(x i).2) = peek y (i,(x i).2)) : x i = y i := by
  simp only [peek,eq_self,↓reduceIte] at h
  split at h
  · exact Prod.ext (Option.some.inj h) (by assumption : (y i).2 = (x i).2).symm
  · contradiction

private theorem pos_same {a c : ℕ} (he : a/4 = c/4)
    (hs : ∀ h : a/4 < m, x ⟨a/4,h⟩ = y ⟨a/4,h⟩) : pos x c = pos y c := by
  have : bit x c = bit y c := by
    unfold bit
    simp only [← he]
    split
    · rw [hs]
    · rfl
  rw [pos,pos,this]

/-- Equality of one logical reply transports the edge and *both* ports.
In particular there is no lookup at the destination to get its return slot. -/
theorem transport (h : (graph hk hm x).Adj u v)
    (he : (address m b u.val (slot K x u v)).bind (peek x) =
          (address m b u.val (slot K x u v)).bind (peek y)) :
    (graph hk hm y).Adj u v ∧ slot K x u v = slot K y u v ∧ slot K x v u = slot K y v u := by
  have ha := graph_adj.mp h
  by_cases ho : oddLink u.val v.val
  · have hr : oddLink v.val u.val := Eq.symm ho
    refine ⟨graph_adj.mpr ⟨ha.1,ha.2.1,?_⟩,by simp [slot,ho],by simp [slot,hr]⟩
    have hn : pos y u.val ≠ pos y v.val := fun e => h.ne
      ((order (hm.trans hk.le) y).injective (Fin.ext e))
    have := pos_odd y u.val
    have := pos_odd y v.val
    unfold oddLink at ho
    omega
  · have hr : ¬ oddLink v.val u.val := fun e => ho (Eq.symm e)
    have hb := even_block h ho
    have hs (h₁ : u.val/4 < m) : x ⟨u.val/4,h₁⟩ = y ⟨u.val/4,h₁⟩ := by
      apply occupied
      simpa only [slot,ite_eq_right ho,dite_eq_left h₁,address,
        dite_eq_left (And.intro h₁ (x ⟨u.val/4,h₁⟩).2.isLt),Option.bind_some] using he
    refine ⟨graph_adj.mpr ⟨ha.1,ha.2.1,?_⟩,?_,?_⟩
    · rw [← pos_same rfl hs,← pos_same hb hs]
      exact ha.2.2
    · simp only [slot,ite_eq_right ho]
      split
      · rw [hs]
      · rfl
    · simp only [slot,ite_eq_right hr,← hb]
      split
      · rw [hs]
      · rfl

end PathPrinting.Hidden
