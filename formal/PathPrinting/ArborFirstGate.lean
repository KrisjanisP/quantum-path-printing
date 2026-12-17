module

public import PathPrinting.ArborTurnBank

@[expose] public section
noncomputable section
namespace PathPrinting.Physical.Halo
open Forest
open scoped Classical

variable {N r l d : ℕ} (n p q : ℕ) (f : TagFields N) (on : Bool)

local notation "u" => Nat.clog 2 N
local notation "span" => u+1+(p+q)
local notation "work" => Foyer N p q span r l
local notation "start" => still N p q span r l

/-- The vertex and spectator registers index slices, including malformed
names and nonzero spectators. Within a slice only the branch and slot mix. -/
def illuminate (x : Bay span r l → work → ℝ) (z : Bay span r l) : work → ℝ :=
  let e := room u p q
  let j := e z.1.1
  cavity n f j.1 z.1.2 z.2 on (fun i => x ((e.symm (j.1,i),z.1.2),z.2)) j.2

theorem illuminate_load (x : Field span r l) :
    illuminate n p q f on (load start x.ofLp) =
      load start (light u n p q (targets N f p).bit on x).ofLp := by
  funext z
  let e := room u p q
  let j := e z.1.1
  let y := fun i => x ((e.symm (j.1,i),z.1.2),z.2)
  exact congrFun (cavity_load n f j.1 z.1.2 z.2 on y) j.2

def opening : {d : ℕ} → Panel n u p d → Field d r l → Field d r l
  | _, .idle, x => x
  | _, .live q _, x => WithLp.toLp 2 fun z =>
    let a := still N p q (u+1+(p+q)) r l
    illuminate n p q f on (load a x.ofLp) z a

theorem opening_live (owners : Fin 2 → Option (Fin n)) (x : Field span r l) :
    opening n p f on (.live q owners) x = light u n p q (targets N f p).bit on x := by
  apply WithLp.ofLp_injective
  funext z
  change illuminate n p q f on (load start x.ofLp) z start = _
  rw [illuminate_load,load,ite_eq_left rfl]

end PathPrinting.Physical.Halo
