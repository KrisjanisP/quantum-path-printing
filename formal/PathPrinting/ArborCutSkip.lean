module

public import PathPrinting.TriadTurn
public import PathPrinting.NumberedMasks

@[expose] public section
namespace PathPrinting.Forest.Screen
open Blocks.Triad SeedWalk

variable {r : ℕ}

abbrev SkipStore (r : ℕ) := Hear (r+1) × Hear (r+1)

def freshSkip (r : ℕ) : SkipStore r := (quiet false,quiet false)

inductive Skip (r : ℕ)
  | lower (g : Ripple.Gate (r+1))
  | upper (g : Ripple.Gate (r+1))

def Skip.act (x : Fin (2^r)) (g : Skip r) (w : SkipStore r) : SkipStore r :=
  let a : Addr (r+1) := Fin.castLE (by rw [Nat.pow_succ]; omega) x
  match g with
  | .lower q => (listen a q w.1,w.2)
  | .upper q => (w.1,listen a q w.2)

theorem Skip.inv (x : Fin (2^r)) (g : Skip r) : Function.Involutive (g.act x) := by
  rintro ⟨u,v⟩
  cases g with
  | lower g => exact congrArg (fun z => (z,v)) (listen_inv _ g u)
  | upper g => exact congrArg (fun z => (u,z)) (listen_inv _ g v)

/-- Reject the skipped code using the interval between two consecutive thresholds. -/
def skip (s : Option (Fin (2^r))) : List (Skip r) :=
  match s with
  | none => []
  | some y =>
    (Ripple.program (r+1) (Ripple.borrow y.val)).map Skip.lower ++
    (Ripple.program (r+1) (Ripple.borrow (y.val+1))).map Skip.upper

def different (w : SkipStore r) := w.1.2 || !w.2.2

theorem skip_run (s : Option (Fin (2^r))) (x : Fin (2^r)) :
    different (sweep Skip.act x (skip s) (freshSkip r)) = decide (some x ≠ s) := by
  cases s with
  | none => rfl
  | some y =>
    let a : Addr (r+1) := Fin.castLE (by rw [Nat.pow_succ]; omega) x
    have lower (q : Ripple.Code (r+1)) (v : Hear (r+1)) :
        sweep Skip.act x (q.map Skip.lower) (quiet false,v) =
          (sweep listen a q (quiet false),v) :=
      sweep_map Skip.act x Skip.lower (listen a) (fun u => (u,v))
        (fun _ _ => rfl) q (quiet false)
    have upper (q : Ripple.Code (r+1)) (u : Hear (r+1)) :
        sweep Skip.act x (q.map Skip.upper) (u,quiet false) =
          (u,sweep listen a q (quiet false)) :=
      sweep_map Skip.act x Skip.upper (listen a) (fun v => (u,v))
        (fun _ _ => rfl) q (quiet false)
    have hc (m : ℕ) (hm : m < 2^(r+1)) :
        sweep listen a (Ripple.program (r+1) (Ripple.borrow m)) (quiet false) =
          quiet (decide (x.val < m)) := by
      rw [listen_run]
      change (Ripple.Code.run _ (Ripple.blank _ false)).2 = _
      rw [Ripple.compare_run hm,Bool.false_xor]
      rfl
    have hy : y.val+1 < 2^(r+1) := by
      have h := y.isLt
      rw [Nat.pow_succ]
      omega
    rw [skip,sweep_append,freshSkip,lower,upper,hc _ (by omega),hc _ hy]
    simp only [different,quiet,← decide_not,← Bool.decide_or,ne_eq,
      Option.some.injEq,Fin.ext_iff]
    exact Bool.decide_congr (by omega)

theorem skip_length (s : Option (Fin (2^r))) :
    (skip s).length ≤ 2*(2*(r+1)+1) := by
  cases s <;> simp only [skip,List.length_nil,List.length_append,List.length_map,
    Ripple.program_length] <;> omega

theorem card_skip (r : ℕ) : Fintype.card (SkipStore r) = 2^(2*(r+3)) := by
  simp only [SkipStore,Hear,Ladder.Bank,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_bool,Fintype.card_fin,← pow_succ,← pow_add]
  congr 1
  omega

end PathPrinting.Forest.Screen
