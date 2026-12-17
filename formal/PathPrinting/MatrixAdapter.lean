module

public import PathPrinting.OracleAdapter

@[expose] public section
noncomputable section
namespace PathPrinting.Physical.Adapter
variable {V : Type} {p : ℕ}

def bit (label : V ↪ Fin (2^p)) (fallback : V) :
    Adapter V (V × V) p 1 0 :=
  let vertex := Function.extend label some (fun _ => none)
  ⟨fun x => (x.1,(vertex x.2).getD fallback),fun _ _ i => i.elim0,
    fun x ys => do
      let y ← vertex x.2
      if ys.1 0 then some (y,label x.1) else none⟩

/-- A padded column redirects to a valid pair, but its result is discarded. -/
theorem bit_supplies (G : SimpleGraph V) (label : V ↪ Fin (2^p)) (fallback : V) :
    (bit label fallback).Supplies (matrixRaw G) (matrix G label) := by
  classical
  rintro ⟨x,i⟩
  simp only [fetch,bit,matrix]
  cases he : Function.extend label some (fun _ => none) i with
  | none => rfl
  | some y =>
    by_cases h : G.Adj x y <;> simp [matrixRaw_eq,h]

end PathPrinting.Physical.Adapter
