module

public import PathPrinting.MemoryCap

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.CutPlan

open SimpleGraph
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {Q : CutPlan G} {r L : ℕ}

/-- A variable-length bit string with length at most b. -/
abbrev Buffer (b : ℕ) := (l : Fin (b+1)) × (Fin l.val → Bool)

def Buffer.ofList {b : ℕ} (l : List Bool) (h : l.length ≤ b) : Buffer b :=
  ⟨⟨l.length,Nat.lt_succ_of_le h⟩, l.get⟩

def Buffer.bytes {b : ℕ} (a : Buffer b) := List.ofFn a.2

theorem Buffer.bytes_ofList {b : ℕ} (l : List Bool) (h : l.length ≤ b) :
    (ofList l h).bytes = l := by simp [ofList,bytes]

/-- Phase, pin, frame count, serialized stamps and frames, counter.
There is no slot for a prefix, a transcript or a saved vertex per level. -/
abbrev Cell (V : Type) (lim : Limits) (B : ℕ) :=
  Bool × V × Fin (lim.size+1) × Buffer lim.size × Fin (B+1)

def Phase.bit : Phase → Bool
  | .enter => false
  | .back => true

theorem Control.depth_le (x : Q.Control r L) (lim : Limits) :
    x.frames.length ≤ (x.image lim).length := by
  have h (s : Stack r L) : s.length ≤ (Frame.bits lim.frame s).length := by
    induction s with
    | nil => exact Nat.zero_le _
    | cons a s ih =>
      have ha : 1 ≤ (Frame.pack lim.frame a).length := by
        cases he : a.tag <;> simp [Frame.pack,he]
        omega
      simp only [Frame.bits,List.flatMap_cons,List.length_append,List.length_cons] at *
      omega
  rw [Control.image,List.length_append]
  exact (h x.frames).trans (Nat.le_add_left _ _)

def Control.store (x : Q.Control r L) (lim : Limits) (B m : ℕ) : Option (Cell V lim B) := by
  classical
  exact if h : x.Fits lim ∧ m ≤ B then
    some (x.phase.bit,x.pin,⟨x.frames.length,Nat.lt_succ_of_le ((x.depth_le lim).trans h.1.2.1)⟩,
      Buffer.ofList (x.image lim) h.1.2.1,⟨m,Nat.lt_succ_of_le h.2⟩)
  else none

def unpack (Q : CutPlan G) (r L : ℕ) {lim : Limits} {B : ℕ} (z : Option (Cell V lim B)) :
    Option (Q.Control r L × ℕ) := do
  let (phase,x,depth,bits,m) ← z
  let (A,tail) := getArray lim.stamp Q.L bits.bytes
  let (s,_) ← Frame.read r L lim.frame depth.val tail
  return (⟨if phase then .back else .enter,s,A,x⟩,m.val)

theorem Control.unpack_store (x : Q.Control r L) (lim : Limits) (B m : ℕ)
    (hm : m ≤ B) :
    unpack Q r L (x.store lim B m) = if x.Fits lim then some (x,m) else none := by
  classical
  by_cases hx : x.Fits lim
  · have hs := hx.2.2
    have he : (if x.phase.bit then Phase.back else Phase.enter) = x.phase := by
      cases x.phase <;> rfl
    simp only [store,dite_eq_left (And.intro hx hm),unpack,Option.bind_eq_bind,
      Option.bind_some,Buffer.bytes_ofList,hs.1,hs.2,he,ite_eq_left hx]
    rfl
  · simp [store,unpack,hx]

end PathPrinting.Forest.CutPlan
