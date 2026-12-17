module

public import PathPrinting.TriadAccess
public import PathPrinting.BitShear
public import PathPrinting.ReversibleOrder

@[expose] public section
namespace PathPrinting.Blocks.Triad
open SeedWalk

variable {X S G U V : Type} {k h d : ℕ}

/-- Compose fixed gates with a read-only input. -/
def sweep (a : X → G → S → S) (x : X) (p : List G) (s : S) :=
  p.foldl (fun u g => a x g u) s

theorem sweep_append (a : X → G → S → S) (x : X) (p q : List G) (s : S) :
    sweep a x (p++q) s = sweep a x q (sweep a x p s) := List.foldl_append

theorem sweep_map (a : X → G → S → S) (x : X) (f : U → G)
    (b : U → V → V) (w : V → S) (ha : ∀ g v, a x (f g) (w v) = w (b g v))
    (p : List U) (v : V) :
    sweep a x (p.map f) (w v) = w (p.foldl (fun z g => b g z) v) := by
  rw [sweep,List.foldl_map]
  exact List.foldl_hom w (fun z g => ha g z)

theorem sweep_back (a : X → G → S → S) (x : X) (ha : ∀ g, Function.Involutive (a x g))
    (p : List G) (s : S) : sweep a x p.reverse (sweep a x p s) = s := by
  induction p generalizing s with
  | nil => rfl
  | cons g p ih =>
    rw [List.reverse_cons,sweep_append]
    change a x g (sweep a x p.reverse (sweep a x p (a x g s))) = s
    rw [ih]
    exact ha g _

abbrev Names (h : ℕ) := Addr h × Addr h
abbrev Hear (h : ℕ) := Ladder.Bank h × Bool
def quiet (t : Bool) : Hear h := (fun _ => false,t)

/-- Discard only the redundant, unchanged name field of a Ripple gate. -/
def listen (x : Addr h) (g : Ripple.Gate h) (s : Hear h) := (g.act (x,s)).2

theorem listen_eq (x : Addr h) (g : Ripple.Gate h) (s : Hear h) :
    (x,listen x g s) = g.act (x,s) := by cases g <;> rfl

theorem listen_inv (x : Addr h) (g : Ripple.Gate h) : Function.Involutive (listen x g) := by
  intro s
  change (g.act (x,listen x g s)).2 = s
  rw [listen_eq,g.act_involutive]

theorem listen_run (x : Addr h) (q : Ripple.Code h) (s : Hear h) :
    sweep listen x q s = (q.run (x,s)).2 := by
  induction q generalizing s with
  | nil => rfl
  | cons g l ih =>
    change sweep listen x l (listen x g s) = (Ripple.Code.run l (g.act (x,s))).2
    rw [ih,listen_eq]

abbrev Sample (k h d : ℕ) := Bundle k (3*h) d × BitVec h × Ladder.Bank h

def clean (x : BitVec h) : Sample k h d := ((0,0,0,0,0,0),x,fun _ => false)

inductive Tick (k h d : ℕ)
  | read (g : Pin k (3*h) d)
  | add (g : Ladder.Gate h)

def Tick.act (v : Names h) : Tick k h d → Sample k h d → Sample k h d
  | .read g, (s,c) => (g.act (taps v) s,c)
  | .add g, (s,c) => (s, g.act (BitVec.ofNat h (digit.symm s.2.2.2.2.2).toNat) c)

theorem Tick.inv (v : Names h) (g : Tick k h d) : Function.Involutive (Tick.act v g) := by
  rintro ⟨s,c⟩
  cases g with
  | read g => exact congrArg (fun z => (z,c)) (g.involutive (taps v) s)
  | add g => simp only [act,g.act_involutive]

theorem read_run (v : Names h) (q : Script k (3*h) d) (s : Bundle k (3*h) d)
    (c : BitVec h × Ladder.Bank h) :
    sweep Tick.act v (q.map Tick.read) (s,c) = (execute q (taps v) s,c) :=
  sweep_map Tick.act v Tick.read (Pin.act (taps v)) (fun s => (s,c)) (fun _ _ => rfl) q s

theorem add_run (v : Names h) (s : Bundle k (3*h) d) (x : BitVec h) :
    sweep Tick.act v ((Ladder.gates h).map Tick.add) (s,x,fun _ => false) =
      (s,x + BitVec.ofNat h (digit.symm s.2.2.2.2.2).toNat,fun _ => false) := by
  let y := BitVec.ofNat h (digit.symm s.2.2.2.2.2).toNat
  exact (sweep_map Tick.act v Tick.add (Ladder.Gate.act y) (Prod.mk s)
    (fun _ _ => rfl) (Ladder.gates h) (x,fun _ => false)).trans
      (congrArg (Prod.mk s) (Ladder.run_gates x y))

/-- The data-dependent addend is one wire followed by literal zeros. -/
def tally (q : Script k (3*h) d) : List (Tick k h d) :=
  q.map Tick.read ++ (Ladder.gates h).map Tick.add ++ q.reverse.map Tick.read

theorem tally_run (v : Names h) (q : Script k (3*h) d) (b : Bool)
    (hb : execute q (taps v) (0,0,0,0,0,0) = (0,0,0,0,0,digit b)) (x : BitVec h) :
    sweep Tick.act v (tally q) (clean x) = clean (x+BitVec.ofNat h b.toNat) := by
  rw [tally,sweep_append,sweep_append,clean,read_run v q,hb,add_run,read_run]
  simp only [Equiv.symm_apply_apply]
  rw [← hb,reverse]
  rfl

theorem tally_length (q : Script k (3*h) d) :
    (tally q).length = 2*q.length+3*h := by
  simp only [tally,List.length_append,List.length_reverse,List.length_map,Ladder.gates_length]
  omega

end PathPrinting.Blocks.Triad
