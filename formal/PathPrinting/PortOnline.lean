module

public import PathPrinting.PortWinner
public import PathPrinting.PortChoice

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Kit
open SimpleGraph Paid

variable {V I : Type} [Fintype V] (A : Kit) (G D : SimpleGraph V) (x y : V)
  (R : Rules) (c : V → ℕ)

/-- The two ways of returning an arrow both consume slots belonging
to the measured occurrence. No list of slot indices is an input. -/
def carry (F : Feed V I) (L : ℕ) (grant : A.Setting → Paid ℕ) (call : ℕ → Backup D) :=
  (A.prepare G c x y).seq fun z =>
    let C := A.dial c z.1 z.2
    (C.portLight D x y R (A.batch z.1) F).seq fun
      | some a => ret (some (Stamped.emit a))
      | none => (grant z).seq fun m =>
        C.portChoice D x y R (A.batch z.1) F L (call m)

theorem carry_eq [DecidableEq V] {F : Feed V I} {f : V → V → I} {l : List I}
    {a : Fetch V I} (h : Reads F D f) (ha : Numbering D a f) (hl : ∀ i, i ∈ l)
    {S : Type} (r : Runner V I S) (L : ℕ) (grant : A.Setting → Paid ℕ) :
    A.carry G D x y R c F L grant (r.attempt D a x y A.b.n) =
      (A.counted G D x y R c a r L grant).send (locate l a) := by
  rw [carry,counted,send_seq]
  congr 1
  funext z
  dsimp only
  rw [Dial.portLight_eq _ _ _ _ _ _ h,← Dial.voteLight_eq,seq_send,send_seq,seq_send]
  congr 1
  funext u
  cases u with
  | none =>
    dsimp only [Option.map_none]
    rw [send_seq]
    congr 1
    funext m
    exact Dial.portChoice_eq _ _ _ _ _ _ h ha hl L _
  | some u =>
    dsimp only [Option.map_some]
    rw [send_ret]
    exact congrArg ret (Stamped.locate_mark ha hl (some u))

end PathPrinting.Electrical.Kit
