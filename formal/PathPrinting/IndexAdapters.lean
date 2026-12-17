module

public import PathPrinting.NumberedRead
public import PathPrinting.RankReturn

@[expose] public section
namespace PathPrinting.Physical

variable {n u : ℕ} (h : n ≤ 2^u)

theorem naming (n : ℕ) : n ≤ 2^Nat.clog 2 (Fintype.card (Fin n)) := by
  rw [Fintype.card_fin]
  exact Nat.le_pow_clog (by decide) _

theorem naming_eq (n : ℕ) :
    Forest.vertexNumber (Fin n) = Fin.castLEEmb (naming n) := by
  ext x
  exact Forest.vertexNumber_fin x

namespace Adapter

/-- No lookup table is needed to interpret arbitrary dirty reply words. -/
def indexed (p : ℕ) : Adapter (Fin n) (Request (Fin n) p) p (1+(u+p)) 0 :=
  ⟨id,fun _ _ i => i.elim0,fun _ y => readJoined h p y.1⟩

def indexedList (p : ℕ) : Adapter (Fin n) (Request (Fin n) p) p (1+u) (2^p) :=
  ⟨id,fun x w j => ((readFlag h w).getD x.1,j),
    fun x ys => do
      let y ← readFlag h ys.1
      let j ← (List.finRange (2^p)).find? (fun i => readFlag h (ys.2 i) = some x.1)
      return (y,j)⟩

def column (x : Fin (2^u)) : Option (Fin n) :=
  if hx : x.val < n then some ⟨x.val,hx⟩ else none

def indexedBit (fallback : Fin n) : Adapter (Fin n) (Fin n × Fin n) u 1 0 :=
  ⟨fun x => (x.1,(column x.2).getD fallback),fun _ _ i => i.elim0,
    fun x ys => do
      let y ← column x.2
      if ys.1 0 then some (y,Fin.castLE h x.1) else none⟩

theorem indexed_eq (p : ℕ) : indexed h p = direct (indexLabel h) p := by
  simp only [indexed,direct,readJoined_eq_unpack]

theorem indexedList_eq (p : ℕ) : indexedList h p = neighbors (indexLabel h) p := by
  simp only [indexedList,neighbors,readFlag_eq_unpack]
  congr 1
  funext x ys
  congr 1
  funext y
  congr 2
  funext i
  exact congrArg (@decide (unpack (indexLabel h) (ys.2 i) = some x.1)) (Subsingleton.elim _ _)

theorem indexedBit_eq (fallback : Fin n) :
    indexedBit h fallback = bit (Fin.castLEEmb h) fallback := by
  have he : Function.extend (Fin.castLEEmb h) some (fun _ => none) = column :=
    funext (extend_castLE_numeric h)
  simp only [indexedBit,bit,he]
  rfl

end Adapter
end PathPrinting.Physical
