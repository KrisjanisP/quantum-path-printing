module

public import PathPrinting.ArborDecode

@[expose] public section
namespace PathPrinting.Physical

/-- A forward list of involutions on a decoder bank. The source and raw
reply wires are preserved. `T` is the instruction alphabet. -/
structure Chip {n u p r l : ℕ} {A : Type} (h : n ≤ 2^u)
    (B : Adapter (Fin n) A p r l) (T Z : Type) where
  code : List T
  act : Request (Fin n) p → Replies r l → T → Z → Z
  inv : ∀ x ys g, Function.Involutive (act x ys g)
  seed : Word (1+(u+p)) → Z
  peek : Z → Word (1+(u+p))
  view : ∀ t, peek (seed t) = t

namespace Chip
open Emit
variable {n u p r l : ℕ} {A T Z : Type} {h : n ≤ 2^u} {B : Adapter (Fin n) A p r l}

def run (C : Chip h B T Z) (x : Request (Fin n) p) (ys : Replies r l) (z : Z) :=
  C.code.foldl (fun w g => C.act x ys g w) z

def delay (u p l : ℕ) := 2*l*(8*u+p+15) + (5*u+p+5)
def width (u p l : ℕ) := (3*u+8)*l + (5*u+4*p+6)

structure Fits [Fintype Z] (C : Chip h B T Z) : Prop where
  decode : ∀ x ys t, C.run x ys (C.seed t) =
    C.seed (xorWord t (flagged (joined (indexLabel h) p) (B.decode x ys)))
  gates : C.code.length ≤ delay u p l
  room : Fintype.card Z ≤ 2^(width u p l)

variable (h : n ≤ 2^u)

def slots (p : ℕ) : Chip h (Adapter.indexed h p) (Gate u p) (Label u p) :=
  ⟨Emit.code u p n,fun _ ys g => g.act (fromSlot ys.1),fun _ _ g => g.involutive _,
    Emit.blank,fun z => z.2.2,fun _ => rfl⟩

def bits (s : Fin n) : Chip h (Adapter.indexedBit h s) (Gate u u) (Label u u) :=
  ⟨Emit.code u u n,fun x ys g => g.act (fromMatrix x.2 (Fin.castLE h x.1) (ys.1 0)),
    fun _ _ g => g.involutive _,Emit.blank,fun z => z.2.2,fun _ => rfl⟩

def neighbors (p : ℕ) :
    Chip h (Adapter.indexedList h p) (Stroke u p) (Board u p) :=
  ⟨listCode u p n,step h,fun x ys g z => play_undo h x ys [g] z,
    start,fun z => z.2.2.2,fun _ => rfl⟩

theorem slots_fit (p : ℕ) : (slots h p).Fits := by
  refine ⟨fun x ys t => ?_,?_,?_⟩
  · rw [← fromSlot_eq h x ys]
    exact code_run h (fromSlot ys.1) t
  · simpa only [slots,delay,mul_zero,zero_mul,zero_add] using code_length u p n
  · rw [Emit.card_label,width,mul_zero,zero_add]

theorem bits_fit (s : Fin n) : (bits h s).Fits := by
  refine ⟨fun x ys t => ?_,?_,?_⟩
  · rw [← fromMatrix_eq h s x ys]
    exact code_run h (fromMatrix x.2 (Fin.castLE h x.1) (ys.1 0)) t
  · simpa only [bits,delay,mul_zero,zero_mul,zero_add] using code_length u u n
  · rw [Emit.card_label,width,mul_zero,zero_add]

theorem neighbors_fit (p : ℕ) : (neighbors h p).Fits :=
  ⟨list_run h,list_length u p n,board_card u p⟩

end Chip
end PathPrinting.Physical
