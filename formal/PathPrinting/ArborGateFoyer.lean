module

public import PathPrinting.ArborGatePivot
public import PathPrinting.ArborGateClose
public import PathPrinting.ArborGateRibbon
public import PathPrinting.ArborWavePulse

@[expose] public section
noncomputable section
namespace PathPrinting.Physical.LocalBit
open Halo Forest Ingress

variable {N n d p q r l : ℕ} {A : Type}

def gateSide (x : Aisle p q → Foyer N p q d r l → ℝ)
    (i : Aisle p q) (y : Foyer N p q d r l) :=
  sweepBits p q (fun k z => x k (y.1,z)) i y.2

theorem gateSide_eq :
    gateSide (p := p) (q := q) (N := N) (d := d) (r := r) (l := l) = sideH := by
  unfold gateSide
  rw [sweepBits_eq]
  rfl

variable (f : TagFields N) (on : Bool)
local notation "u" => Nat.clog 2 N

def gateCavity (n : ℕ) (v : IdWord N) (dst : Word d) (ys : Replies r l)
    (x : Aisle p q → Foyer N p q d r l → ℝ) :=
  gateSide (gatePivot n f v dst ys on (gateSide x))

theorem gateCavity_eq (n : ℕ) (v : IdWord N) (dst : Word d) (ys : Replies r l) :
    gateCavity (p := p) (q := q) f on n v dst ys = cavity n f v dst ys on := by
  unfold gateCavity
  rw [gateSide_eq,gatePivot_eq]
  rfl

def gateLaunch (n p : ℕ) : {d : ℕ} → (J : Panel n u p d) →
    Act (Bay d r l) (Foyer N p (cells J) d r l)
  | _, .idle => id
  | _, .live q _ => fun x z =>
    let e := room u p q
    let j := e z.1.1
    gateCavity f on n j.1 z.1.2 z.2 (fun i => x ((e.symm (j.1,i),z.1.2),z.2)) j.2

def gateFinale {v : ℕ} (e : n ≤ 2^v) (p : ℕ) :
    {d : ℕ} → Panel n v p d → Act (Bay d r l) (Booth d)
  | _, .idle => id
  | _, .live q b => gateClose (PinPhase.labels e p q b) on

variable (e : n ≤ 2^Nat.clog 2 N) (J : Panel n (Nat.clog 2 N) p d)

theorem gateLaunch_eq : gateLaunch (r := r) (l := l) f on n p J = launch n p f on J := by
  cases J with
  | idle => rfl
  | live q b =>
    funext x z
    simp only [gateLaunch,gateCavity_eq]
    rfl

theorem gateFinale_eq : gateFinale (r := r) (l := l) on e p J = finale e p on J := by
  cases J with
  | idle => rfl
  | live q b => exact funext fun _ => funext fun _ => funext fun _ => gateClose_eq _ _ _ _ _

/-- The central permutation is a parameter. Its proof may be supplied by
the oracle compiler, without taking any clean slice at the interfaces. -/
def shell (m : Equiv.Perm (Bay d r l × A)) :=
  three (gateLaunch f on n p J) (transit m) (gateFinale on e p J)

theorem shell_eq (S : Reader A d r l) (O : A → Word r) {m : Equiv.Perm (Bay d r l × A)}
    (hm : m = (S.move.run O).2.2 on) :
    shell f on e J m = extended e f J on S O := by
  rw [shell,gateLaunch_eq,gateFinale_eq,hm]
  rfl

end PathPrinting.Physical.LocalBit
