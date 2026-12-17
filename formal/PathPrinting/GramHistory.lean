module

public import PathPrinting.GramRecord

@[expose] public section
noncomputable section
namespace PathPrinting.Deferred.Panel
variable {I X H A B C V : Type} [Fintype I] [Fintype B] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (p : Press I A H B C V) (o : X → I → A) (T : ℕ)

def before (t : Fin (T+1)) (x : X) : Joint I (Shelf B T) H :=
  pack (store (Nat.le_of_lt_succ t.isLt)) (p.branch (o x) t.val)

def history : Place I X T → Bank (Shelf B T) H
  | (false,t,x,i) => before p o T t x i
  | (true,t,x,i) => p.oracle T (o x i) (before p o T t x i)

/-- In finite dimensions the history table is exactly the circuit trace. -/
theorem history_eq [FiniteDimensional ℂ H] :
    history p o T = record (p.circuit T) o T := by
  funext z
  rcases z with ⟨_|_,t,x,i⟩ <;>
    simp only [history,record,p.state (Nat.le_of_lt_succ t.isLt)] <;> rfl

/-- Direct validation also works with an infinite-dimensional workspace.
Only the span of a finite table will have to be embedded and extended. -/
theorem valid_history : Valid o (history p o T) where
  start _ _ _ := rfl
  mass b t x := by
    cases b <;> simp only [history,before,LinearIsometry.norm_map,pack_norm,p.total]
  answer t u x y i j ha := by
    simp only [history,ha,LinearIsometry.inner_map_map]
  next t x y := by
    let h := Nat.le_of_lt_succ t.castSucc.isLt
    have post (a : X) :
        (fun i => history p o T (true,t.castSucc,a,i)) =
        (pack (store h) (p.probe (o a) (p.branch (o a) t.val))).ofLp :=
      p.oracle_pack h (o a) _
    have he := p.expand_inner (p.probe (o x) (p.branch (o x) t.val))
      (p.probe (o y) (p.branch (o y) t.val))
    have he' := pack_inner (store h) (p.probe (o x) (p.branch (o x) t.val))
      (p.probe (o y) (p.branch (o y) t.val))
    have hn := pack_inner (store (Nat.le_of_lt_succ t.succ.isLt))
      (p.branch (o x) t.succ.val) (p.branch (o y) t.succ.val)
    rw [PiLp.inner_apply] at he' hn
    simp_rw [show ∀ a i, history p o T (true,t.castSucc,a,i) = _ from
      fun a i => congrFun (post a) i]
    exact he'.trans (he.symm.trans hn.symm)

theorem history_read [DecidableEq V] (x : X) (w : List V) :
    ‖yes (p.printed T) w (fun i => history p o T (false,Fin.last T,x,i))‖^2 =
      (p.stream T (o x) w).toReal := by
  rw [p.stream_eq,p.output_prob]
  exact pack_read (store le_rfl) _ (p.printed T) w

end PathPrinting.Deferred.Panel
