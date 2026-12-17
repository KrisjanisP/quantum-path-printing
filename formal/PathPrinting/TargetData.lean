module

public import PathPrinting.TargetMenu

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

abbrev TargetData (V : Type) (r : ℕ) :=
  Option V × Option (Hash.Seed r × Fin (r+1) × Fin (2^r+1) ×
    Option (Fin (2^r) × Option (Fin (2^r))))

def TargetMenu.data {V : Type} {r : ℕ} : TargetMenu V r → TargetData V r
  | .blank => (none, none)
  | .only x => (some x, none)
  | .forward _ seed j bound => (none, some (seed, j, bound, none))
  | .bucket _ seed j k except bound => (none, some (seed, j, bound, some (k, except)))

def TargetMenu.labels {V : Type} {r : ℕ} (M : TargetMenu V r)
    (f : V ↪ Hash.Bits r) : V ↪ Hash.Bits r :=
  match M with
  | .blank | .only _ => f
  | .forward g _ _ _ | .bucket g _ _ _ _ _ => g

def TargetData.test {V : Type} {r : ℕ} (c : V → ℕ) (f : V ↪ Hash.Bits r)
    (d : TargetData V r) (y : V) : Bool :=
  match d with
  | (_, some (seed, j, bound, none)) => (TargetMenu.forward f seed j bound).test c y
  | (_, some (seed, j, bound, some (k, except))) =>
      (TargetMenu.bucket f seed j k except bound).test c y
  | (some x, none) => (TargetMenu.only x : TargetMenu V r).test c y
  | (none, none) => (TargetMenu.blank : TargetMenu V r).test c y

theorem TargetMenu.data_test {V : Type} {r : ℕ} (M : TargetMenu V r)
    (c : V → ℕ) (f : V ↪ Hash.Bits r) :
    TargetData.test c (M.labels f) M.data = M.test c := by
  cases M <;> rfl

end PathPrinting.Forest
