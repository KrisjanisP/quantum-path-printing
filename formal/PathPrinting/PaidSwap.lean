module

public import PathPrinting.Paid

@[expose] public section
noncomputable section
namespace PathPrinting.Paid

variable {A B C : Type}

theorem seq_swap (p : Paid A) (q : Paid B) (f : A → B → Paid C) :
    p.seq (fun a => q.seq (f a)) = q.seq (fun b => p.seq (fun a => f a b)) := by
  simp only [seq, PMF.map_bind, PMF.map_comp, Function.comp_def]
  rw [PMF.bind_comm]
  congr 1
  funext b
  congr 1
  funext a
  congr 1
  funext c
  simp [Nat.add_left_comm]

theorem seq_assoc (p : Paid A) (q : A → Paid B) (f : B → Paid C) :
    (p.seq q).seq f = p.seq (fun a => (q a).seq f) := by
  simp only [seq, PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp,
    Function.comp_def]
  congr 1
  funext a
  congr 1
  funext b
  congr 1
  funext c
  simp [Nat.add_assoc]

theorem seq_ret (p : Paid A) : p.seq Paid.ret = p := by
  simp [seq, ret, PMF.pure_map, PMF.bind_pure]

theorem ret_seq (a : A) (f : A → Paid B) : (ret a).seq f = f a := by
  simp only [seq, ret, PMF.pure_bind, Nat.zero_add]
  exact PMF.map_id (f a)

end PathPrinting.Paid
