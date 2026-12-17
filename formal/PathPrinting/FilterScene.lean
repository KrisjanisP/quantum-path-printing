module

public import PathPrinting.LocalScan
public import PathPrinting.OuterLaw
public import PathPrinting.StampScan

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.CutPlan
open SeedWalk
variable {V : Type} {G : SimpleGraph V} (Q : CutPlan G)

/-- Every field is tied to the same hierarchy tape. Boundary searches
replay two levels of the same stamp array. No validity of the stamps,
the endpoints, or the sampled estimates is assumed. -/
inductive Scene (σ : Q.Seeds) (i : ℕ) : SimpleGraph V → (Sym2 V → Bool) → Type where
  | plain (a : Q.Stamps) :
      Scene σ i (Q.filterAt σ a i) (fun _ => false)
  | boundary (a : Q.Stamps) (j : ℕ) :
      Scene σ i (Q.filterAt σ a i) (outside (Q.filterAt σ a j))
  | single (a : Q.Stamps) (k : Fin Q.L) :
      Scene σ i (Q.filterAt σ a i) (Q.singleHit σ (i+1) k)
  | combined (a : Q.Stamps) (S : Finset (Fin Q.L)) :
      Scene σ i (Q.filterAt σ a i) (Q.combinedHit σ (i+1) S)

theorem Scene.subgraph {Q : CutPlan G} {σ : Q.Seeds} {i : ℕ}
    {F : SimpleGraph V} {P : Sym2 V → Bool} (h : Q.Scene σ i F P) : F ≤ G := by
  cases h <;> exact G.deleteEdges_le _

variable [Fintype V]

structure Source (σ : Q.Seeds) where
  packing : Packing (halfSeed (Fintype.card V)) Q.r
  word : Q.CutTape
  generated : σ = seeds packing word
  standard : ∀ hu : 0 < Nat.clog 2 (Fintype.card V),
    HEq packing (tapeLayouts (Fintype.card V) hu).1

structure RootSource (σ : Q.Seeds) (T : ℕ) extends Q.Source σ where
  dyadic : ∃ k : ℕ, T = 2^k

end PathPrinting.Forest.CutPlan
