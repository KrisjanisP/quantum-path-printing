module

public import PathPrinting.LongSlot
public import PathPrinting.MatrixPorts

@[expose] public section
noncomputable section
namespace PathPrinting.Hidden
open Physical

variable {n K m b p : ℕ} (hk : K < n) (hm : 4*m ≤ K) (hb : 0 < b) (hw : b < 2^p)

def number (K : ℕ) (hw : b < 2^p) (x : Tape m b) (u v : Fin n) : Fin (2^p) :=
  ⟨slot K x u v,lt_of_le_of_lt (slot_le _ _ _ _) hw⟩

/-- Use locations 0,...,b-1 for the variable links and slot b for the
fixed links. A last vertex with only a fixed link uses slot 0. -/
def wiring (x : Tape m b) : Ports (graph hk hm x) p := by
  classical
  let live := fun (u : Fin n) (i : Fin (2^p)) (v : Fin n) =>
    (graph hk hm x).Adj u v ∧ i = number K hw x u v
  refine ⟨number K hw x,fun u i =>
    if h : ∃ v, live u i v then some (h.choose,number K hw x h.choose u) else none,?_⟩
  intro u i v j
  split
  next h =>
    obtain ⟨ha,hi⟩ := h.choose_spec
    constructor
    · intro he
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj he)
      exact ⟨ha,hi,rfl⟩
    · rintro ⟨hv,he,rfl⟩
      rw [slot_injective hb ha hv (congrArg Fin.val (hi.symm.trans he))]
  next h =>
    exact iff_of_false (by simp) (fun he => h ⟨v,he.1,he.2.1⟩)

theorem wiring_spec (x : Tape m b) (u : Fin n) (i : Fin (2^p)) (v : Fin n) (j : Fin (2^p)) :
    (wiring hk hm hb hw x).ask u i = some (v,j) ↔
      (graph hk hm x).Adj u v ∧ i.val = slot K x u v ∧ j.val = slot K x v u := by
  rw [(wiring hk hm hb hw x).spec,Fin.ext_iff,Fin.ext_iff (a := j)]
  rfl

theorem wiring_pad (x : Tape m b) (u : Fin n) (i : Fin (2^p)) (h : b < i.val) :
    (wiring hk hm hb hw x).ask u i = none := by
  cases he : (wiring hk hm hb hw x).ask u i with
  | none => rfl
  | some a =>
    have ht := ((wiring_spec hk hm hb hw x u i a.1 a.2).mp he).2.1
    exact (h.not_ge (ht.le.trans (slot_le _ _ _ _))).elim

include hb hw in
private theorem retain_reply (u : Fin n) (i : Fin (2^p)) (x y : Tape m b)
    (he : (address m b u.val i.val).bind (peek x) = (address m b u.val i.val).bind (peek y))
    (v : Fin n) (j : Fin (2^p))
    (h : (wiring hk hm hb hw x).ask u i = some (v,j)) :
    (wiring hk hm hb hw y).ask u i = some (v,j) := by
  obtain ⟨ha,hi,hj⟩ := (wiring_spec hk hm hb hw x u i v j).mp h
  rw [hi] at he
  obtain ⟨hy,hu,hv⟩ := transport ha he
  exact (wiring_spec hk hm hb hw y u i v j).mpr ⟨hy,hi.trans hu,hj.trans hv⟩

theorem wiring_local (u : Fin n) (i : Fin (2^p)) (x y : Tape m b)
    (he : (address m b u.val i.val).bind (peek x) = (address m b u.val i.val).bind (peek y)) :
    (wiring hk hm hb hw x).ask u i = (wiring hk hm hb hw y).ask u i := by
  apply Option.ext
  rintro ⟨v,j⟩
  exact ⟨retain_reply hk hm hb hw u i x y he v j, retain_reply hk hm hb hw u i y x he.symm v j⟩

end PathPrinting.Hidden
