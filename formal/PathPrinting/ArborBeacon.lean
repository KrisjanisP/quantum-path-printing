module

public import PathPrinting.ArborThresholdPair
public import PathPrinting.ArborBeaconSpec

@[expose] public section
namespace PathPrinting.Forest.Beacon
open Blocks.Triad

variable {r n : ℕ}

abbrev Store (r : ℕ) :=
  (Screen.RowStore r × Bool) × (Screen.RowStore r × Bool) × Checks r

def start (r : ℕ) : Store r := ((Screen.clean r,false),(Screen.clean r,false),ready r)

inductive Gate (r : ℕ)
  | high (g : Screen.Row r)
  | low (g : Screen.Row r)
  | check (g : Check r)

def Gate.act (v : Fin (2^r) × Hash.Bits r) : Gate r → Store r → Store r
  | .high g, (a,b,c) => (g.act v.2 a,b,c)
  | .low g, (a,b,c) => (a,g.act v.2 b,c)
  | .check g, (a,b,c) => (a,b,g.act v.1 c)

theorem Gate.inv (v : Fin (2^r) × Hash.Bits r) (g : Gate r) : Function.Involutive (g.act v) := by
  rintro ⟨a,b,c⟩
  cases g with
  | high g => exact congrArg (fun z => (z,b,c)) (g.inv _ a)
  | low g => exact congrArg (fun z => (a,z,c)) (g.inv _ b)
  | check g => exact congrArg (fun z => (a,b,z)) (g.inv _ c)

def Plan.gates (p : Plan r) (w : ℕ) : List (Gate r) :=
  (Screen.row p.seed p.shift w p.high).map Gate.high ++
  (Screen.row p.seed p.shift w p.low).map Gate.low ++
  (checks p.avoid p.bound).map Gate.check

def Plan.flag (p : Plan r) (z : Store r) :=
  p.combine z.1.2 z.2.1.2 (Screen.different z.2.2.1) z.2.2.2.2

theorem Plan.gates_run (p : Plan r) (w : ℕ) (x : Fin (2^r)) (v : Hash.Bits r) :
    p.flag (sweep Gate.act (x,v) (p.gates w) (start r)) = p.test w x v := by
  let e := (Screen.clean r,false)
  have hh (t : List (Screen.Row r)) :
      sweep Gate.act (x,v) (t.map Gate.high) (start r) =
        (sweep Screen.Row.act v t e,e,ready r) :=
    sweep_map Gate.act (x,v) Gate.high (Screen.Row.act v)
      (fun z => (z,e,ready r)) (fun _ _ => rfl) t e
  have hl (t : List (Screen.Row r)) (a : Screen.RowStore r × Bool) :
      sweep Gate.act (x,v) (t.map Gate.low) (a,e,ready r) =
        (a,sweep Screen.Row.act v t e,ready r) :=
    sweep_map Gate.act (x,v) Gate.low (Screen.Row.act v)
      (fun z => (a,z,ready r)) (fun _ _ => rfl) t e
  have hc (t : List (Check r)) (a b : Screen.RowStore r × Bool) :
      sweep Gate.act (x,v) (t.map Gate.check) (a,b,ready r) =
        (a,b,sweep Check.act x t (ready r)) :=
    sweep_map Gate.act (x,v) Gate.check (Check.act x)
      (fun z => (a,b,z)) (fun _ _ => rfl) t (ready r)
  obtain ⟨ha,hb⟩ := checks_run x p.avoid p.bound
  rw [gates,sweep_append,sweep_append,hh,hl,hc]
  simp only [flag,e,Screen.row_run,Bool.false_xor,ha,hb,test]

def taps (n : ℕ) (x : IdWord n) := (extend n x,vertexInput n x)

theorem flag_run (n : ℕ) (f : TagFields n) (w : ℕ) (x : IdWord n) :
    (plan n f).flag (sweep Gate.act (taps n x) ((plan n f).gates w)
      (start (Direction.width n))) = TagFields.scan n f w x :=
  ((plan n f).gates_run w _ _).trans (plan_test n f w x)

theorem Plan.gates_length (p : Plan r) (w : ℕ) :
    (p.gates w).length ≤ 2*Hash.probeCost r + 3*(2*(r+1)+1) := by
  have hc := checks_length p.avoid p.bound
  simp only [gates,List.length_append,List.length_map,Screen.row_length]
  omega

theorem card_store (r : ℕ) : Fintype.card (Store r) = 2^(7*r+15) := by
  unfold Store
  rw [Fintype.card_prod,Fintype.card_prod (α := Screen.RowStore r),Screen.card_row,
    Fintype.card_bool,Fintype.card_prod (α := Screen.RowStore r × Bool) (β := Checks r),Fintype.card_prod (α := Screen.RowStore r),
    Fintype.card_bool,Screen.card_row,card_checks,← pow_succ,← pow_add,← pow_add]
  congr 1
  omega

end PathPrinting.Forest.Beacon
