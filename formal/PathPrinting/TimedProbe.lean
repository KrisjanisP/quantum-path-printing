module

public import PathPrinting.TreePrefix
public import PathPrinting.TreeVector
public import PathPrinting.TerminalMenu

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Terminal

open Schedule
variable {I : Type} {J : ℕ}

def follow (e : Index J → ℝ) (o : Option (Fin (J+1))) :=
  (o.map fun j => e (j,true)).getD 0

/-- At most one follow-up is inspected. On calibration failure the
last-clock follow-up is allowed in the invoice but never required. -/
theorem reading_tree (i : I) (J n : ℕ) :
    Tree (menu I J n) (fun e => (reading (e i),powers n (e i))) (fun e => powers n (e i)) := by
  let o := fun e : Matrix I J => first (e i) (1/128)
  let f := fun j : Fin (J+1) => fun e : Matrix I J => e i (j,false)
  let d := fun j : Fin (J+1) => fun _ : Matrix I J => n*steps (tick j.val) 10
  have h (j : Fin (J+1)) : Tree (menu I J n) (fun e => (f j e,d j e)) (d j) :=
    (Tree.ask (q := menu I J n) (i,j,false)).map (fun v => (v,n*steps (tick j.val) 10))
  have ho : Tree (menu I J n) (fun e => (o e,upTo n (o e))) (fun e => upTo n (o e)) := by
    have ht := Tree.first (f := f) (d := d) h (1/128)
    have he (e : Matrix I J) : first (K := J) (fun z => f z.1 e) (1/128) = o e := by
      rfl
    simpa only [he,upTo,d] using ht
  have hnext (x : Option (Fin (J+1)) × ℕ) :
      Tree (menu I J n) (fun e => (follow (e i) x.1,x.2 + extra n x.1))
        (fun _ => extra n x.1) := by
    rcases x with ⟨_ | j,b⟩
    · exact (Tree.pure (0,b + extra n (J := J) none)).weaken (fun _ => Nat.zero_le _)
    · exact (Tree.ask (q := menu I J n) (i,j,true)).map (fun v => (v,b + extra n (some j)))
  have hb := Tree.bind (fun x e => (follow (e i) x.1,x.2+extra n x.1))
    (fun x _ => extra n x.1) ho hnext
  simpa only [reading,powers_split,o,follow] using hb

theorem roots_tree (k J n : ℕ) :
    Tree (menu (Fin k) J n)
      (fun e => ((fun i => passes (e i)),∑ i, powers n (e i))) (fun e => ∑ i, powers n (e i)) := by
  have ht := Tree.vector (q := menu (Fin k) J n) (I := Fin k)
    (f := fun i e => (reading (e i),powers n (e i)))
    (d := fun i e => powers n (e i)) (fun i : Fin k => reading_tree i J n)
  exact ht.map (fun v => ((fun i => decide (1/4 < (v i).1)),∑ i, (v i).2))

theorem timed_roots (k J n M : ℕ) :
    let c := fun e : Matrix (Fin k) J => ∑ i, powers n (e i)
    Tree (menu (Fin k) J n) (fun e =>
      if c e ≤ M then (some (fun i => passes (e i)),c e) else (none,M))
      (fun e => min (c e) M) :=
  (roots_tree k J n).interrupt M

end PathPrinting.Forest.Terminal
