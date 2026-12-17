module

public import PathPrinting.ArborCarry

@[expose] public section
namespace PathPrinting.Physical.Emit

variable {n u p : ℕ}

def fromList {u p : ℕ} (a : Word (1+u)) (j : Word (1+p)) : Input u p :=
  ⟨Selector.candidate a, Selector.flag a, Selector.flag j, Selector.candidate j⟩

def fromSlot {u p : ℕ} (y : Word (1+(u+p))) : Input u p :=
  let parts := (SeedWalk.joinDigits 1 (u+p)).symm y
  let fields := (SeedWalk.joinDigits u p).symm parts.2
  ⟨indexBits u fields.1, parts.1 0, true, indexBits p fields.2⟩

def fromMatrix {u : ℕ} (i k : Fin (2^u)) (b : Bool) : Input u u :=
  ⟨i, b, true, k⟩

theorem fromList_eq (h : n ≤ 2^u) (x : Request (Fin n) p) (ys : Replies (1+u) (2^p)) :
    (fromList ys.1 (flagged (digits p)
      ((List.finRange (2^p)).find? (fun i => readFlag h (ys.2 i) = some x.1)))).answer n =
        (Adapter.indexedList h p).decode x ys := by
  change _ = (do
    let y ← readFlag h ys.1
    let j ← (List.finRange (2^p)).find? (fun i => readFlag h (ys.2 i) = some x.1)
    return (y,j))
  generalize (List.finRange (2^p)).find? (fun i => readFlag h (ys.2 i) = some x.1) = j
  have hr : readFlag h ys.1 =
      if Selector.flag ys.1 then
        if hv : (Selector.candidate ys.1).val < n then
          some ⟨(Selector.candidate ys.1).val,hv⟩
        else none
      else none := rfl
  rw [hr]
  cases j <;> by_cases hf : Selector.flag ys.1 = true <;>
    by_cases hv : (Selector.candidate ys.1).val < n <;>
    simp only [Selector.flag, Selector.candidate, SeedWalk.joinDigits,
      Equiv.coe_fn_symm_mk] at hf hv <;>
    simp [fromList, Input.answer, flagged, Selector.flag, Selector.candidate,
      SeedWalk.joinDigits, indexBits_digits, hf, hv]

theorem fromSlot_eq (h : n ≤ 2^u) (x : Request (Fin n) p) (ys : Replies (1+(u+p)) 0) :
    (fromSlot (u := u) (p := p) ys.1).answer n = (Adapter.indexed h p).decode x ys := by
  let a := fromSlot (u := u) (p := p) ys.1
  change a.answer n = (if a.lead then
    if hv : a.vertex.val < n then some (⟨a.vertex.val,hv⟩,a.port) else none else none)
  have hb : a.back = true := rfl
  cases hf : a.lead <;> by_cases hv : a.vertex.val < n <;> simp [Input.answer, hb, hf, hv]

theorem fromMatrix_eq (h : n ≤ 2^u) (s : Fin n) (x : Request (Fin n) u) (ys : Replies 1 0) :
    (fromMatrix x.2 (Fin.castLE h x.1) (ys.1 0)).answer n =
      (Adapter.indexedBit h s).decode x ys := by
  by_cases hv : x.2.val < n <;> cases hb : ys.1 0 <;>
    simp [fromMatrix, Input.answer, Adapter.indexedBit, Adapter.column, hv, hb]

theorem fromSlot_vertex_bit (y : Word (1+(u+p))) (i : Fin u) :
    (fromSlot (u := u) (p := p) y).vertex.val.testBit i.val =
      y (Fin.natAdd 1 (Fin.castAdd p i)) := by
  rw [← indexBits_symm_testBit, fromSlot, Equiv.symm_apply_apply]
  rfl

theorem fromSlot_port_bit (y : Word (1+(u+p))) (i : Fin p) :
    (fromSlot (u := u) (p := p) y).port.val.testBit i.val =
      y (Fin.natAdd 1 (Fin.natAdd u i)) := by
  rw [← indexBits_symm_testBit, fromSlot, Equiv.symm_apply_apply]
  rfl

theorem fromSlot_lead_bit (y : Word (1+(u+p))) :
    (fromSlot (u := u) (p := p) y).lead = y (Fin.castAdd (u+p) (0 : Fin 1)) := rfl

end PathPrinting.Physical.Emit
