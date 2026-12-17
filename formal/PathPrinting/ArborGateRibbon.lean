module

public import PathPrinting.ArborGateWing

@[expose] public section
namespace PathPrinting.Physical.LocalBit
open Halo Comparison

variable {p q : ℕ}

abbrev Rotation (p q : ℕ) := Fin p ⊕ Fin (p+q)

def ribbon (p q : ℕ) : List (Rotation p q) :=
  (wires p).map Sum.inl ++ (wires (p+q)).map Sum.inr

theorem ribbon_length (p q : ℕ) : (ribbon p q).length = p+(p+q) := by
  simp only [ribbon,List.length_append,List.length_map,wires_length]

noncomputable section

abbrev Wave (p q : ℕ) := Aisle p q → Wing p q → ℝ

/-- Two controlled Hadamard instructions. The short one fixes all high
slot bits and needs both the short branch and the captured range bit. -/
def rotateBit (x : Wave p q) : Rotation p q → Wave p q
  | .inl k, (false,i), z =>
    let a := (weave p q).symm i
    if z.2 then wireH p k (fun j => x (false,weave p q (a.1,j)) z) a.2 else x (false,i) z
  | .inr k, (true,i), z => wireH (p+q) k (fun j => x (true,j) z) i
  | _, j, z => x j z

private theorem short_run (s : List (Fin p)) (x : Wave p q) (a : Fin (2^q)) (z : Wing p q)
    (hz : z.2 = true) :
    (fun j => (s.map Sum.inl).foldl rotateBit x (false,weave p q (a,j)) z) =
      s.foldl (fun w k => wireH p k w) (fun j => x (false,weave p q (a,j)) z) := by
  induction s generalizing x with
  | nil => rfl
  | cons k s ih =>
    rw [List.map_cons,List.foldl_cons,List.foldl_cons,ih]
    congr 1
    funext j
    simp only [rotateBit,Equiv.symm_apply_apply,hz,ite_true]

private theorem long_run (s : List (Fin (p+q))) (x : Wave p q) (z : Wing p q) :
    (fun j => (s.map Sum.inr).foldl rotateBit x (true,j) z) =
      s.foldl (fun w k => wireH (p+q) k w) (fun j => x (true,j) z) := by
  induction s generalizing x with
  | nil => rfl
  | cons k s ih => exact ih (rotateBit x (.inr k))

private theorem fixed {K : Type} (s : List K) (f : K → Rotation p q) (x : Wave p q)
    (i : Aisle p q) (z : Wing p q) (h : ∀ k w, rotateBit w (f k) i z = w i z) :
    (s.map f).foldl rotateBit x i z = x i z := by
  induction s generalizing x with
  | nil => rfl
  | cons k s ih => exact (ih (rotateBit x (f k))).trans (h k x)

theorem ribbon_short (x : Wave p q) (i : Fin (2^(p+q))) (z : Wing p q) :
    (ribbon p q).foldl rotateBit x (false,i) z =
      stripe p q z.2 (fun j => x (false,j) z) i := by
  rw [ribbon,List.foldl_append,fixed _ Sum.inr _ _ _ (fun _ _ => rfl)]
  obtain ⟨⟨a,j⟩,rfl⟩ := (weave p q).surjective i
  cases hz : z.2 with
  | false =>
    exact fixed _ Sum.inl _ _ _ (fun _ _ => by simp [rotateBit,hz])
  | true =>
    simp only [stripe,Equiv.symm_apply_apply,ite_true,serialH]
    exact congrFun (short_run (wires p) x a z hz) j

theorem ribbon_long (x : Wave p q) (i : Fin (2^(p+q))) (z : Wing p q) :
    (ribbon p q).foldl rotateBit x (true,i) z =
      serialH (p+q) (fun j => x (true,j) z) i := by
  rw [ribbon,List.foldl_append]
  let w := ((wires p).map Sum.inl).foldl rotateBit x
  have he : (fun j => w (true,j) z) = fun j => x (true,j) z :=
    funext fun _ => fixed _ Sum.inl _ _ _ (fun _ _ => rfl)
  exact (congrFun (long_run (wires (p+q)) w z) i).trans
    (congrArg (fun y => serialH (p+q) y i) he)

def sweepBits (p q : ℕ) (x : Wave p q) :=
  wingPullback p q ((ribbon p q).foldl rotateBit (wingPullback p q x))

theorem sweepBits_eq (p q : ℕ) : sweepBits p q = wing p q := by
  rw [← gateWing_eq]
  funext x
  unfold sweepBits gateWing
  apply congrArg (wingPullback p q)
  funext ⟨b,i⟩ z
  cases b
  · exact ribbon_short _ _ _
  · exact ribbon_long _ _ _

end
end PathPrinting.Physical.LocalBit
