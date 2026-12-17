module

public import PathPrinting.ArborDecodeLaw
public import PathPrinting.ArborCapture

@[expose] public section
namespace PathPrinting.Physical.Ingress

variable {n u p r l : ℕ} {A T Z : Type}

def codeWord (h : n ≤ 2^u) (p : ℕ) (v : Bool) (x : Request (Fin n) p) :=
  SeedWalk.joinDigits 1 (u+p) (fun _ => v,joined (indexLabel h) p x)

structure Leads {h : n ≤ 2^u} {B : Adapter (Fin n) A p r l}
    (P : Selector.Pinout u B) (C : Chip h B T Z) where
  wires : Selector.Wiring (Word (1+(u+p))) u p r l
  act : Word (1+(u+p)) → Replies r l → T → Z → Z
  inv : ∀ x ys g, Function.Involutive (act x ys g)
  lead : ∀ v x, wires.first (codeWord h p v x) = P.wires.first x
  lane : ∀ v x y j, wires.rest (codeWord h p v x) y j = P.wires.rest x y j
  works : ∀ v x ys g, act (codeWord h p v x) ys g = C.act x ys g

/-- Read the two payload fields without inspecting the flag or checking the vertex range. -/
def rawRequest (w : Word (1+(u+p))) : Request (Fin (2^u)) p :=
  let a := Emit.fromSlot (u := u) (p := p) w
  (a.vertex,a.port)

theorem rawRequest_codeWord (h : n ≤ 2^u) (p : ℕ) (v : Bool)
    (x : Request (Fin n) p) : rawRequest (codeWord h p v x) = (Fin.castLE h x.1,x.2) := by
  simp [rawRequest,codeWord,joined,SeedWalk.joinDigits,Emit.fromSlot,indexLabel,indexBits_digits]

def slots (h : n ≤ 2^u) (p : ℕ) : Leads (Selector.Pinout.slots h p) (Chip.slots h p) where
  wires :=
    let P := Selector.Pinout.slots (u := u) le_rfl p
    ⟨fun w => P.wires.first (rawRequest w),fun _ _ j => j.elim0⟩
  act := fun _ ys g => g.act (Emit.fromSlot ys.1)
  inv := fun _ _ g => g.involutive _
  lead := by
    intro v x
    change (Selector.Pinout.slots (u := u) le_rfl p).wires.first
      (rawRequest (codeWord h p v x)) = _
    rw [rawRequest_codeWord]
    rfl
  lane := fun _ _ _ j => j.elim0
  works := fun _ _ _ _ => rfl

def neighbors (h : n ≤ 2^u) (p : ℕ) :
    Leads (Selector.Pinout.neighbors h p) (Chip.neighbors h p) := by
  let P := Selector.Pinout.neighbors (u := u) le_rfl p
  let C := Chip.neighbors (u := u) le_rfl p
  refine ⟨⟨fun w => P.wires.first (rawRequest w),fun w y j => P.wires.rest (rawRequest w) y j⟩,
    fun w => C.act (rawRequest w),fun w => C.inv (rawRequest w),?_,?_,?_⟩
  · intro v x
    change P.wires.first (rawRequest (codeWord h p v x)) = _
    rw [rawRequest_codeWord]
    rfl
  · intro v x y j
    change P.wires.rest (rawRequest (codeWord h p v x)) y j = _
    rw [rawRequest_codeWord]
    rfl
  · intro v x ys g
    rw [rawRequest_codeWord]
    cases g <;> rfl

def bits (h : n ≤ 2^u) (s : Fin n) :
    Leads (Selector.Pinout.bits h s) (Chip.bits h s) := by
  let P := Selector.Pinout.bits (u := u) le_rfl (Fin.castLE h s)
  let C := Chip.bits (u := u) le_rfl (Fin.castLE h s)
  refine ⟨⟨fun w => P.wires.first (rawRequest w),fun _ _ j => j.elim0⟩,
    fun w => C.act (rawRequest w),fun w => C.inv (rawRequest w),?_,fun _ _ _ j => j.elim0,?_⟩
  · intro v x
    change P.wires.first (rawRequest (codeWord h u v x)) = _
    rw [rawRequest_codeWord]
    rfl
  · intro v x ys g
    rw [rawRequest_codeWord]
    rfl

end PathPrinting.Physical.Ingress
