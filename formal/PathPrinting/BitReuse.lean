module

public import PathPrinting.BitWave
public import PathPrinting.BitLanes

@[expose] public section
noncomputable section
namespace PathPrinting.Bits

open Comparison Slots
variable {b k W : ℕ} {I B H : Type} [Fintype I] [Fintype B]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Lay out each of the fourteen words in the low lanes of a W-bit
word. A stage can overwrite the previous stage's numerator. -/
def Chain.writes (h : width b ≤ W) : {k : ℕ} → Chain b k → Code 7 W
  | _, .nil => []
  | _, .next q p => q.code.wide h ++ p.writes h

def Driver.writes (d : Driver b k) (h : width b ≤ W) : Code 7 W :=
  d.load.wide h ++ d.phases.writes h

theorem Chain.writes_length (p : Chain b k) (h : width b ≤ W) :
    (p.writes h).length = p.cost := by
  induction p with
  | nil => rfl
  | next q p ih => rw [writes,cost,List.length_append,Code.wide_length,ih]

theorem Driver.writes_length (d : Driver b k) (h : width b ≤ W) :
    (d.writes h).length = d.cost := by
  rw [writes,cost,List.length_append,Code.wide_length,Chain.writes_length]

/-- The first projection is the final content of the same workspace.
The second projection is the induced quantum evolution. Restriction
to low lanes in `wordAt` is just a choice of input wire positions. -/
def Chain.tape (h : width b ≤ W) (U : H →L[ℝ] H) :
    {k : ℕ} → Chain b k → Duo 7 W → Duo 7 W × (Wave b k H →ₗ[ℝ] Wave b k H)
  | _, .nil, m => (m,LinearMap.id)
  | i+1, .next q p, m =>
    let m' := (q.code.wide h).run m
    let a := (wordAt (view h m' q.out) 1).toNat
    let t := p.tape h U m'
    (t.1,stack (branch b a i U true) (t.2.comp (branch b a i U false)))

def Driver.tape (d : Driver b k) (h : width b ≤ W) (U : H →L[ℝ] H) (m : Duo 7 W) :=
  d.phases.tape h U ((d.load.wide h).run m)

theorem Chain.tape_eq (p : Chain b k) (h : width b ≤ W) (U : H →L[ℝ] H)
    (m : Duo 7 W) :
    p.tape h U m = ((p.writes h).run m,p.evolve U (view h m)) := by
  induction p generalizing m with
  | nil => rfl
  | next q p ih =>
    rw [tape,writes,ih,Chain.evolve,Code.wide_run]
    simp only [Code.run,List.foldl_append]

theorem Driver.tape_eq (d : Driver b k) (h : width b ≤ W) (U : H →L[ℝ] H)
    (m : Duo 7 W) :
    d.tape h U m = ((d.writes h).run m,d.evolve U (view h m)) := by
  rw [tape,writes,Chain.tape_eq,Code.wide_run,Driver.evolve]
  simp only [Code.run,List.foldl_append]

variable (d : Driver b k) (h : width b ≤ W) (U : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I)
  (hu : ∀ v, ‖U v‖ = ‖v‖) (m : Duo 7 W) (e : Ancillas b k × I ↪ B)

def Driver.wideMap := (amplitudes b k I).conj (d.tape h U m).2

theorem Driver.wideMap_eq : d.wideMap h U m = d.realMap U (view h m) := by
  rw [wideMap,Driver.tape_eq]
  rfl

include hu in
theorem Driver.wideMap_energy (v : Ancillas b k × I → ℝ) :
    (∑ i, (d.wideMap h U m v i)^2) = ∑ i, (v i)^2 := by
  rw [wideMap_eq]
  exact d.realMap_energy U hu _ _

def Driver.wideUnitary (hu : ∀ v, ‖U v‖ = ‖v‖) (m : Duo 7 W) (e : Ancillas b k × I ↪ B) :
    EuclideanSpace ℂ B ≃ₗᵢ[ℂ] EuclideanSpace ℂ B :=
  complexLift (padMap e (d.wideMap h U m))
    (padMap_energy e _ (d.wideMap_energy h U hu m))

theorem Driver.wideUnitary_eq :
    d.wideUnitary h U hu m e = d.unitary U hu (view h m) e := by
  have hr := d.wideMap_eq h U m
  unfold wideUnitary unitary
  congr 2

end PathPrinting.Bits
