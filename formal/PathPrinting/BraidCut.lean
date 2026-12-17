module

public import PathPrinting.RailPoint

@[expose] public section
namespace PathPrinting.Hidden.Braid

inductive Kind where
  | beam
  | west
  | east
  deriving DecidableEq

inductive Seam where
  | one
  | two
  | three
  deriving DecidableEq

open Kind Seam
instance : Fintype Kind := ⟨{beam,west,east},fun t => by cases t <;> simp⟩
instance : Fintype Seam := ⟨{one,two,three},fun t => by cases t <;> simp⟩

abbrev Draw (m : ℕ) := Fin m × Fin m
variable {m : ℕ}

/-- Common number of vertices on the connector and each hanging arm. -/
def size (m e : ℕ) := 12*m + e

/-- Number of vertices up to and including the last vertex before the cut. -/
def cut (e : ℕ) (d : Draw m) : Kind → Seam → ℕ
  | beam, one   => 3*m - d.1.val - d.2.val
  | beam, two   => 6*m - d.1.val
  | beam, three => 9*m - d.2.val
  | west, one   => 3*m - d.1.val - d.2.val
  | west, two   => 6*m - 2*d.2.val
  | west, three => 9*m - d.1.val - d.2.val
  | east, one   => 3*m + e + d.1.val
  | east, two   => 6*m + e + d.2.val
  | east, three => 9*m + e + d.1.val + d.2.val

theorem sorted (e : ℕ) (d : Draw m) (t : Kind) :
    0 < cut e d t one ∧ cut e d t one < cut e d t two ∧
      cut e d t two < cut e d t three ∧ cut e d t three < size m e := by
  cases t <;> simp only [cut,size] <;> omega

theorem interior (e : ℕ) (d : Draw m) (t : Kind) (s : Seam) :
    0 < cut e d t s ∧ cut e d t s < size m e := by
  have h := sorted e d t
  cases s <;> omega

/-- Addresses at the three new junctions, in the old lists. Positions
are zero-based; an edge is oriented along its new list. -/
def splice (e : ℕ) (d : Draw m) : Kind → Seam → (Kind × ℕ) × (Kind × ℕ)
  | beam, one   => ((west,cut e d west one-1),(east,cut e d east two))
  | beam, two   => ((east,cut e d east three-1),(west,cut e d west two))
  | beam, three => ((west,cut e d west three-1),(east,cut e d east one-1))
  | west, one   => ((beam,cut e d beam one-1),(east,cut e d east one))
  | west, two   => ((east,cut e d east two-1),(beam,cut e d beam two))
  | west, three => ((beam,cut e d beam three-1),(west,cut e d west three))
  | east, one   => ((beam,cut e d beam three),(west,cut e d west one))
  | east, two   => ((west,cut e d west two-1),(beam,cut e d beam one))
  | east, three => ((beam,cut e d beam two-1),(east,cut e d east three))

theorem splice_injective (e : ℕ) (t : Kind) (s : Seam) :
    Function.Injective (fun d : Draw m => ((splice e d t s).1.2,(splice e d t s).2.2)) := by
  intro a b he
  cases t <;> cases s <;> simp only [splice,cut,Prod.mk.injEq] at he <;>
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

theorem cut_fiber (e : ℕ) (t : Kind) (s : Seam) :
    ∃ f : Draw m → Fin m, Function.Injective (fun d => (cut e d t s,f d)) := by
  cases t <;> cases s
  all_goals
    first
    | exact ⟨Prod.fst, fun a b he => by
        simp only [cut,Prod.mk.injEq,Fin.ext_iff] at he
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))⟩
    | exact ⟨Prod.snd, fun a b he => by
        simp only [cut,Prod.mk.injEq,Fin.ext_iff] at he
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))⟩

end PathPrinting.Hidden.Braid
