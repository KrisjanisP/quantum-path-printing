module

public import PathPrinting.OracleAdapter

@[expose] public section
noncomputable section
namespace PathPrinting.Physical.Adapter
variable {V : Type} {G : SimpleGraph V} {u p : ℕ}

/-- One forward query. All reverse ports are queried, even after a hit.
An empty forward slot uses the original vertex as a dummy address. -/
def neighbors (label : V ↪ Word u) (p : ℕ) :
    Adapter V (Request V p) p (1+u) (2^p) := by
  classical
  exact ⟨id,fun x w j => ((unpack label w).getD x.1,j),
    fun x ys => do
      let y ← unpack label ys.1
      let j ← (List.finRange (2^p)).find? (fun i => unpack label (ys.2 i) = some x.1)
      return (y,j)⟩

theorem neighbors_supplies (label : V ↪ Word u) (L : Lists G p) :
    (neighbors label p).Supplies (L.raw label) L.ports := by
  classical
  rintro ⟨x,i⟩
  simp only [fetch,neighbors,id_eq,Lists.raw,unpack_flagged,Lists.ports]
  cases he : L.neighbor x i with
  | none => rfl
  | some y => rfl

end PathPrinting.Physical.Adapter
