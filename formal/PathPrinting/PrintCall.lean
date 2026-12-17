module

public import PathPrinting.PrintLaw

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Scheme
open SimpleGraph GraphFlow Paid

variable {V I : Type} [DecidableEq V] [Fintype V]

def descend (F : Script.Maker V I) (D : SimpleGraph V) (read : Fetch V I) (x y : V) :
    Option (Arrow V I) → Script V I
  | none => .halt false
  | some a =>
    let e := s(a.src,a.dst)
    let child := F (D.deleteEdges {e}) (Runner.remove read e)
    (child x a.src).pipe (.put a (child a.dst y))

/-- Every ordinary or dry descent consumes one frame. At zero frames
only the empty route may succeed. A dry descent starts a fresh writer
using this very same recursion, with the smaller frame allowance. -/
def build (C : Scheme) (G : SimpleGraph V) (c : V → ℕ) (slots : List I) :
    ℕ → Script.Maker V I
  | 0 => fun _ _ x y => .halt (decide (x = y))
  | k+1 => fun D read x y =>
    if x = y then .halt true else
      let F := build C G c slots k
      .ask (C.choose G c slots D read x y (Script.runner F (Script.fuel k) C.fee))
        (descend F D read x y)

theorem build_self (C : Scheme) (G D : SimpleGraph V) (c : V → ℕ) (slots : List I)
    (k : ℕ) (read : Fetch V I) (x : V) :
    C.build G c slots k D read x x = .halt true := by
  cases k <;> simp [build]

/-- Uniform bound on the number of outer writer ticks. It holds on
faulty histories as well. A request tick has its own paid cost. -/
theorem build_fits (C : Scheme) (G : SimpleGraph V) (c : V → ℕ) (slots : List I)
    (k : ℕ) (D : SimpleGraph V) (read : Fetch V I) (x y : V) :
    (C.build G c slots k D read x y).Fits (Script.fuel k) := by
  induction k generalizing D read x y with
  | zero => exact Script.fuel_pos _
  | succ k ih =>
    simp only [build]
    split
    · exact Script.fuel_pos _
    · refine ⟨Script.fuel_pos _,?_⟩
      rintro (_|a)
      · simp [descend,Script.Fits,Script.fuel]
      · exact (ih _ _ _ _).node (ih _ _ _ _) a

def printer (C : Scheme) (G : SimpleGraph V) (c : V → ℕ) (slots : List I) :=
  Script.runner (C.build G c slots (2*C.depth)) (Script.fuel (2*C.depth)) C.fee

end PathPrinting.Electrical.Scheme
