module

public import PathPrinting.HashProbe
public import PathPrinting.TriadTurn

@[expose] public section
namespace PathPrinting.Forest.Screen

open Blocks.Triad

variable {r : ℕ}

abbrev RowStore (r : ℕ) := Hash.Bits r × (Fin (r+2) → Bool)

def clean (r : ℕ) : RowStore r := (0,fun _ => false)

inductive Row (r : ℕ)
  | tap (s : Hash.Seed r) (g : Hash.Tap r)
  | test (j w : ℕ) (g : Ripple.Gate (r+1))

def Row.act (x : Hash.Bits r) : Row r → RowStore r × Bool → RowStore r × Bool
  | .tap s g, ((y,c),b) => ((y + Hash.contribution g s x,c),b)
  | .test j w g, ((y,c),b) =>
    let z := listen (Hash.window y j w) g (c,b)
    ((y,z.1),z.2)

theorem Row.inv (x : Hash.Bits r) (g : Row r) : Function.Involutive (g.act x) := by
  rintro ⟨⟨y,c⟩,b⟩
  cases g with
  | tap s g =>
    exact congrArg (fun z => ((z,c),b)) (Hash.run_reverse [g] s x y)
  | test j w g =>
    exact congrArg (fun z : Hear (r+1) => ((y,z.1),z.2))
      (listen_inv (Hash.window y j w) g (c,b))

/-- Compute the hash, compare its window, then uncompute the hash. -/
def row (s : Hash.Seed r) (j w : ℕ) (k : Fin (2^r+1)) : List (Row r) :=
  (Hash.gates r).map (Row.tap s) ++
    (Ripple.program (r+1) (Ripple.borrow k)).map (Row.test j w) ++
    (Hash.gates r).reverse.map (Row.tap s)

theorem row_run (s : Hash.Seed r) (x : Hash.Bits r) (j w : ℕ)
    (k : Fin (2^r+1)) (b : Bool) :
    sweep Row.act x (row s j w k) (clean r,b) = (clean r,b ^^ Hash.below s x j w k) := by
  have taps (p : List (Hash.Tap r)) (y : Hash.Bits r)
      (c : Fin (r+2) → Bool) (t : Bool) :
      sweep Row.act x (p.map (Row.tap s)) ((y,c),t) = ((Hash.run p s x y,c),t) :=
    sweep_map Row.act x (Row.tap s) (fun g z => z + Hash.contribution g s x)
      (fun z => ((z,c),t)) (fun _ _ => rfl) p y
  have hk : k.val < 2^(r+1) := by
    rw [pow_succ]
    have hp : 0 < 2^r := Nat.pow_pos (by decide)
    have h := k.isLt
    omega
  let p := Ripple.program (r+1) (Ripple.borrow k)
  have tests (y : Hash.Bits r) :
      sweep Row.act x (p.map (Row.test j w)) ((y,fun _ => false),b) =
        ((y,fun _ => false),b ^^ decide ((Hash.window y j w).val < k.val)) := by
    let a := Hash.window y j w
    have h : sweep listen a p (quiet b) = quiet (b ^^ decide (a.val < k.val)) := by
      rw [listen_run]
      change ((Ripple.program (r+1) (Ripple.borrow k)).run (Ripple.blank a b)).2 = _
      rw [Ripple.compare_run hk]
      rfl
    exact (sweep_map Row.act x (Row.test j w) (listen a)
      (fun u => ((y,u.1),u.2)) (fun _ _ => rfl) p (quiet b)).trans
      (congrArg (fun u => ((y,u.1),u.2)) h)
  dsimp only [p] at tests
  rw [row,sweep_append,sweep_append,clean,taps (Hash.gates r),tests,taps,Hash.run_reverse,
    Hash.run_gates,zero_add,Hash.below_eq]
  rfl

theorem row_length (s : Hash.Seed r) (j w : ℕ) (k : Fin (2^r+1)) :
    (row s j w k).length = Hash.probeCost r := by
  simp only [row,List.length_append,List.length_map,List.length_reverse,Hash.gates_length,
    Ripple.program_length,Hash.probeCost]
  omega

theorem card_row (r : ℕ) : Fintype.card (RowStore r) = 2^(2*r+2) := by
  simp only [RowStore,Hash.Bits,Fintype.card_prod,Fintype.card_pi_const,
    Fintype.card_bool,ZMod.card,← pow_add]
  congr 1
  omega

end PathPrinting.Forest.Screen
