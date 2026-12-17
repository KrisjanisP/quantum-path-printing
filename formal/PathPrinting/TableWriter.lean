module

public import PathPrinting.TableProgram
public import PathPrinting.TableDesk
public import PathPrinting.WriterRank
public import PathPrinting.SilentTick

@[expose] public section
noncomputable section
namespace PathPrinting.Balls.Table
open Paid PathPrinting.Balls.Stream

/-- The pending call stays at the head of the desk during the whole
table computation. Its endpoints need no other saved copy. -/
abbrev Work (V : Type) (A R m : ℕ) := Desk V R m × Option (Register V A R m)

variable {V : Type} {A R m : ℕ}

def idle (A R m : ℕ) (z : Stack V) : Work V A R m := (desk R m z,none)

def replace (n : ℕ) (x y : V) (rest : Stack V) (q : Cell V) : Stack V :=
  match q.2 with
  | .inl r => r.map Command.write ++ rest
  | .inr z => .call n x z :: .call n z y :: rest

variable [LinearOrder V] {ask : Node V}

def busy (A R m : ℕ) (z : Stack V) (s : State V) : Work V A R m :=
  (desk R m z,some (pack A R m s))

/-- One writer command, or one table transition. The unfinished
table never writes to the stream. -/
def tick (ask : Node V) (A R m : ℕ) : Scribe V (Work V A R m) :=
  fun w => match readDesk w.1 with
  | [] => ret (.inl true)
  | .write v :: rest => ret (.inr (some v,idle A R m rest))
  | .call 0 _ _ :: rest => ret (.inr (none,idle A R m rest))
  | .call (n+1) x y :: rest =>
    match w.2 with
    | none => ret (.inr (none,w.1,some (pack A R m (.enter m {x} {y} []))))
    | some u =>
      let s := unpack u
      match output s with
      | some g => ret (.inr (none,idle A R m (replace n x y rest (getCell g x y))))
      | none => (Table.step ask s).send (fun t => .inr (none,w.1,some (pack A R m t)))

def revise (n : ℕ) (x y : V) (rest : Stack V) (g : Grid V) :=
  replace n x y rest (getCell g x y)

theorem call_eq (ask : Node V) (m n : ℕ) (x y : V) (rest : Stack V) :
    Stream.step ask m (.call (n+1) x y :: rest) =
      (build ask m {x} {y}).send (fun g => .inr (none,revise n x y rest g)) := rfl

omit [LinearOrder V] in
theorem return_eq {S : Type} {t : Scribe V S} {s u : S} {v : Option V}
    (h : t s = ret (.inr (v,u))) (k d : ℕ) :
    t.limited (k+1) s d = (t.limited k u d).send (Scribe.keep v) := by
  simp only [Scribe.limited,h,timeout,ret,PMF.pure_map,Nat.zero_le,↓reduceIte,
    PMF.pure_bind,Nat.sub_zero,Nat.zero_add,send]

omit [LinearOrder V] in
theorem skip_eq {S : Type} {t : Scribe V S} {s u : S}
    (h : t s = ret (.inr (none,u))) (k d : ℕ) :
    t.limited (k+1) s d = t.limited k u d := by
  rw [return_eq h]
  exact Paid.send_id _

theorem tick_active {n : ℕ} {x y : V} {rest : Stack V}
    (hz : Plan m R (.call (n+1) x y :: rest)) {s : State V} (hs : Live A R m s)
    (ho : output s = none) :
    let z := Command.call (n+1) x y :: rest
    tick ask A R m (busy A R m z s) =
      (Table.step ask s).send (fun u => .inr (none,busy A R m z u)) := by
  simp only [tick,busy,read_desk hz,unpack_pack hs,ho]

theorem tick_done {n : ℕ} {x y : V} {rest : Stack V}
    (hz : Plan m R (.call (n+1) x y :: rest)) {s : State V} (hs : Live A R m s)
    {g : Grid V} (ho : output s = some g) :
    tick ask A R m (busy A R m (.call (n+1) x y :: rest) s) =
      ret (.inr (none,idle A R m (revise n x y rest g))) := by
  simp only [tick,busy,read_desk hz,unpack_pack hs,ho,revise]

end PathPrinting.Balls.Table
