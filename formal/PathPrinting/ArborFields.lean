module

public import PathPrinting.ArborAssemble
public import PathPrinting.IndexBus

@[expose] public section
namespace PathPrinting.Physical.Ingress

variable {n u p q : ℕ}

structure Fields (u p q : ℕ) where
  vertex : Fin (2^u)
  aux : Bool
  slot : Fin (2^(p+q))

def fields (u p q : ℕ) (x : Word (u+1+(p+q))) : Fields u p q :=
  let parts := (SeedWalk.joinDigits (u+1) (p+q)).symm x
  let taps := (SeedWalk.joinDigits u 1).symm parts.1
  ⟨indexBits u taps.1, taps.2 0, indexBits (p+q) parts.2⟩

def Fields.input (z : Fields u p q) (ok : Bool) : Emit.Input u p :=
  ⟨z.vertex,!z.aux,ok,indexBits p (fun i => z.slot.val.testBit i.val)⟩

def read (h : n ≤ 2^u) (p q : ℕ) (x : Word (u+1+(p+q))) :
    Option (Request (Fin n) p) :=
  match parseBus h p q x with
  | some (v, .inl i) => some (v,i)
  | _ => none

theorem input_eq (h : n ≤ 2^u) (p q : ℕ) (x : Word (u+1+(p+q))) :
    let z := fields u p q x
    (z.input (decide (z.slot.val < 2^p))).answer n = read h p q x := by
  let z := fields u p q x
  change (z.input (decide (z.slot.val < 2^p))).answer n = read h p q x
  have hr : parseBus h p q x =
      if hv : z.vertex.val < n then
        if z.aux then some (⟨z.vertex.val,hv⟩, Sum.inr z.slot)
        else if hs : z.slot.val < 2^p then some (⟨z.vertex.val,hv⟩, Sum.inl ⟨z.slot.val,hs⟩)
        else none
      else none := rfl
  unfold read
  rw [hr]
  by_cases hv : z.vertex.val < n
  · cases ha : z.aux
    · by_cases hs : z.slot.val < 2^p
      · have hp : indexBits p (fun i => z.slot.val.testBit i.val) = ⟨z.slot.val,hs⟩ :=
          indexBits_digits p ⟨z.slot.val,hs⟩
        simp [Fields.input, Emit.Input.answer, hv, ha, hs, hp]
      · simp [Fields.input, Emit.Input.answer, hv, ha, hs]
    · simp [Fields.input, Emit.Input.answer, hv, ha]
  · simp [Fields.input, Emit.Input.answer, hv]

theorem request_eq (h : n ≤ 2^u) (p q : ℕ) (s : Fin n) (x : Word (u+1+(p+q))) :
    (read h p q x).getD (s,0) = busRequest h p q s x := by
  unfold read busRequest
  cases parseBus h p q x with
  | none => rfl
  | some a => rcases a with ⟨v,j⟩; cases j <;> rfl

theorem fields_vertex_bit (x : Word (u+1+(p+q))) (i : Fin u) :
    (fields u p q x).vertex.val.testBit i.val =
      x (Fin.castAdd (p+q) (Fin.castAdd 1 i)) := by
  rw [← indexBits_symm_testBit, fields, Equiv.symm_apply_apply]
  rfl

theorem fields_aux (x : Word (u+1+(p+q))) :
    (fields u p q x).aux = x (Fin.castAdd (p+q) (Fin.natAdd u (0 : Fin 1))) := rfl

theorem fields_slot_bit (x : Word (u+1+(p+q))) (i : Fin (p+q)) :
    (fields u p q x).slot.val.testBit i.val = x (Fin.natAdd (u+1) i) := by
  rw [← indexBits_symm_testBit, fields, Equiv.symm_apply_apply]
  rfl

end PathPrinting.Physical.Ingress
