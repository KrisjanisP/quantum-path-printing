module

public import PathPrinting.TableRegisters
public import PathPrinting.TableSolve
public import PathPrinting.TrimRecipe

@[expose] public section
noncomputable section
namespace PathPrinting

def Recipe.post {Q : Pricing} {X Y : Type} (t : Recipe Q X) (f : X → Y) : Recipe Q Y :=
  t.follow fun x => .stop (f x)

theorem Recipe.post_law {Q : Pricing} {X Y : Type} (t : Recipe Q X) (f : X → Y) :
    (t.post f).law = t.law.send f := by
  rw [post,law_follow,← Paid.seq_ret (t.law.send f),Paid.seq_send]
  rfl

namespace Balls.Table
open Paid
variable {V : Type} [LinearOrder V] {A R m : ℕ} {ask : Node V} {Q : Pricing}

/-- The only external routine is one node. Neither recursion nor a
previously computed table is hidden in that interface. -/
structure Engine (Q : Pricing) (ask : Node V) where
  node : Finset V → Finset V → Recipe Q (Reply V)
  law : ∀ X Y, (node X Y).law = ask X Y

namespace Engine
variable (E : Engine Q ask)

def issue : State V → Recipe Q (State V)
  | .enter 0 _ _ fs => .stop (.leave [] fs)
  | .enter (n+1) X Y fs => (E.node X Y).post (descend n X Y fs)
  | .leave g [] => .stop (.leave g [])
  | .leave g (.left n X Z Y :: fs) => .stop (.enter n Z Y (.right X Z Y g :: fs))
  | .leave g (.right X Z Y l :: fs) => .stop (.leave (merge X Z Y l g) fs)

theorem issue_law (s : State V) : (E.issue s).law = step ask s := by
  cases s with
  | enter n X Y fs =>
    cases n with
    | zero => rfl
    | succ n => rw [issue,Recipe.post_law,E.law,step]
  | leave g fs =>
    cases fs with
    | nil => rfl
    | cons f fs => cases f <;> rfl

def pulse (w : Register V A R m) : Recipe Q (Register V A R m) :=
  (E.issue (unpack w)).post (pack A R m)

theorem pulse_law (w : Register V A R m) : (E.pulse w).law = advance ask w := by
  rw [pulse,Recipe.post_law,issue_law,advance]

/-- Each iteration reads one bounded register; only its replacement
is passed to the next iteration. Halting needs no remaining debit. -/
def loop : ℕ → Register V A R m → Recipe Q (Grid V)
  | 0, _ => .stop []
  | k+1, w => match output (unpack w) with
    | some g => .stop g
    | none => (E.pulse w).follow (loop k)

theorem loop_law (ha : Safe ask A R) (k : ℕ) {s : State V} (hs : Live A R m s) :
    (E.loop k (pack A R m s)).law = solve ask k s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [loop,unpack_pack hs,solve]
    cases output s with
    | some g => rfl
    | none =>
      dsimp only
      rw [Recipe.law_follow,pulse_law,advance,unpack_pack hs,seq_send]
      apply seq_congr
      intro u i hu
      exact ih (hs.advance ha hu)

def table (A R m : ℕ) (X Y : Finset V) (d : ℕ) :=
  E.loop (4*d+2) (pack A R m (.enter m X Y []))

theorem table_law (ha : Safe ask A R) (hp : Productive ask)
    {X Y : Finset V} (hx : X.card ≤ A) (hy : Y.card ≤ A) (m d : ℕ) :
    (E.table A R m X Y d).law.timeout d = (build ask m X Y).timeout d := by
  rw [table,E.loop_law ha _ (Live.start hx hy),hp.build_eq]

end Engine
end Balls.Table
end PathPrinting
