module

public import PathPrinting.ContestChoose
public import PathPrinting.ContestTime

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Kit
open SimpleGraph GraphFlow Paid

variable {V I S : Type} [DecidableEq V] [Fintype V] (A : Kit) (G D : SimpleGraph V)
  (c : V → ℕ) (x y : V) (R : Rules) (read : Fetch V I) (r : Runner V I S)
  (grant : A.Setting → Paid ℕ)

/-- In the order of the printing algorithm. Only the budget and cutoff
precede the live loop; no second-row vector is passed to the controller. -/
def online :=
  (A.assess G D c x y R).seq fun
    | (_,some s) => ret (some s)
    | (z,none) => (grant z).seq fun m =>
        (A.dial c z.1 z.2).chooseFresh D x y R (A.batch z.1)
          (r.attempt D read x y A.b.n m)

/-- Move the independent grant past both rows, then interchange fresh
draws with the corresponding probes and comparisons. This preserves
the entire joint law, including charges on erroneous replies. -/
theorem online_eq :
    A.online G D c x y R read r grant = A.race G D c x y R read r grant := by
  rw [online,race,inspect,screen,seq_assoc,seq_assoc]
  congr 1
  funext t
  rcases t with ⟨z,(_|s)⟩
  · simp only [seq_send,Dial.chooseFresh_eq,Runner.decideRow]
    rw [seq_swap]
    congr 1
    funext a
    rw [seq_swap]
    rfl
  · simp only [ret_seq]

end PathPrinting.Electrical.Kit
