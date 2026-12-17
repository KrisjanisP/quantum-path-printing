module

public import PathPrinting.ArborCutRow
public import PathPrinting.ArborCutSkip

@[expose] public section
namespace PathPrinting.Forest.Beacon

open Blocks.Triad Screen

variable {r : ℕ}

abbrev Checks (r : ℕ) := SkipStore r × Hear (r+1)

def ready (r : ℕ) : Checks r := (freshSkip r,quiet false)

inductive Check (r : ℕ)
  | avoid (g : Skip r)
  | limit (g : Ripple.Gate (r+1))

def Check.act (x : Fin (2^r)) : Check r → Checks r → Checks r
  | .avoid g, (u,v) => (g.act x u,v)
  | .limit g, (u,v) =>
    let a : Addr (r+1) := Fin.castLE (by rw [Nat.pow_succ]; omega) x
    (u,listen a g v)

theorem Check.inv (x : Fin (2^r)) (g : Check r) :
    Function.Involutive (Check.act x g) := by
  rintro ⟨u,v⟩
  cases g with
  | avoid g => exact congrArg (fun z => (z,v)) (g.inv x u)
  | limit g => exact congrArg (fun z => (u,z)) (listen_inv _ g v)

/-- Use separate work banks for the skipped code and the strict threshold. -/
def checks (b : Option (Fin (2^r))) (k : Fin (2^r+1)) : List (Check r) :=
  (skip b).map Check.avoid ++
    (Ripple.program (r+1) (Ripple.borrow k)).map Check.limit

theorem checks_run (x : Fin (2^r)) (b : Option (Fin (2^r))) (k : Fin (2^r+1)) :
    let z := sweep Check.act x (checks b k) (ready r)
    different z.1 = decide (some x ≠ b) ∧ z.2.2 = decide (x.val < k.val) := by
  let a : Addr (r+1) := Fin.castLE (by rw [Nat.pow_succ]; omega) x
  have ha :
      sweep Check.act x ((skip b).map Check.avoid) (freshSkip r,quiet false) =
        (sweep Skip.act x (skip b) (freshSkip r),quiet false) :=
    sweep_map Check.act x Check.avoid (Skip.act x) (fun u => (u,quiet false))
      (fun _ _ => rfl) (skip b) (freshSkip r)
  have hl (q : Ripple.Code (r+1)) (u : SkipStore r) :
      sweep Check.act x (q.map Check.limit) (u,quiet false) =
        (u,sweep listen a q (quiet false)) :=
    sweep_map Check.act x Check.limit (listen a) (fun v => (u,v))
      (fun _ _ => rfl) q (quiet false)
  have hk : k.val < 2^(r+1) := by
    rw [Nat.pow_succ]
    have hp : 0 < 2^r := Nat.pow_pos (by decide)
    have h := k.isLt
    omega
  have hc : sweep listen a (Ripple.program (r+1) (Ripple.borrow k)) (quiet false) =
      quiet (decide (x.val < k.val)) := by
    rw [listen_run]
    change (Ripple.Code.run _ (Ripple.blank _ false)).2 = _
    rw [Ripple.compare_run hk,Bool.false_xor]
    rfl
  dsimp only
  rw [checks,ready,sweep_append,ha,hl,hc]
  exact ⟨skip_run b x,rfl⟩

theorem checks_length (b : Option (Fin (2^r))) (k : Fin (2^r+1)) :
    (checks b k).length ≤ 3*(2*(r+1)+1) := by
  have h := skip_length b
  simp only [checks,List.length_append,List.length_map,Ripple.program_length]
  omega

theorem card_checks (r : ℕ) : Fintype.card (Checks r) = 2^(3*(r+3)) := by
  have hHear : Fintype.card (Hear (r+1)) = 2^(r+3) := by
    simp only [Hear,SeedWalk.Ladder.Bank,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
      Fintype.card_bool,← pow_succ]
  rw [Fintype.card_prod,card_skip,hHear,← pow_add]
  congr 1
  omega

end PathPrinting.Forest.Beacon
