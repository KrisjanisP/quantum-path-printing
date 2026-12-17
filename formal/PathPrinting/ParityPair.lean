module

public import PathPrinting.ParityTable

@[expose] public section
namespace PathPrinting.Hidden.Parity

variable {r q b : ℕ}

private theorem rival_full (x : Board r q b) (w : Row r) (j : Fin r)
    (a c : Site q b) (hx : Full x w) :
    Full (Function.update (Function.update x w (move (x w,a))) (other w j)
      (move (x (other w j),c))) (other w j) := by
  let v := other w j
  let y := Function.update (Function.update x w (move (x w,a))) v (move (x v,c))
  have hv : v ≠ w := other_ne w j
  change Full y v
  intro i
  by_cases hi : i = v
  · subst i
    have hp : parity (x v) = 1 := by simpa only [ite_eq_right hv] using hx v
    simp only [y,Function.update_self,parity_move,hp,eq_self,ite_true]
    decide
  · by_cases hw : i = w
    · subst i
      have hp : parity (x w) = 0 := by simpa only [eq_self,ite_true] using hx w
      simp only [y,Function.update_of_ne hv.symm,Function.update_self,parity_move,hp,
        ite_eq_right hv.symm,zero_add]
    · have hp : parity (x i) = 1 := by simpa only [ite_eq_right hw] using hx i
      simp only [y,Function.update_of_ne hi,Function.update_of_ne hw,hp,ite_eq_right hi]

/-- Change the winning row and its rival, retaining the sites needed to undo both moves. -/
def rival (r q b : ℕ) : Equiv.Perm (Input r q b × Draw r q b) :=
  Function.Involutive.toPerm (fun z =>
    let x := z.1.val.1
    let w := z.1.val.2
    let v := other w z.2.1
    let a := z.2.2.1
    let c := z.2.2.2
    let y := Function.update (Function.update x w (move (x w,a))) v (move (x v,c))
    (⟨(y,v),by exact rival_full x w z.2.1 a c z.1.property⟩,(w.2,old (x v,c),old (x w,a)))) (by
      intro z
      let x := z.1.val.1
      let w := z.1.val.2
      let v := other w z.2.1
      let a := z.2.2.1
      let c := z.2.2.2
      let y := Function.update (Function.update x w (move (x w,a))) v (move (x v,c))
      have hv : v ≠ w := other_ne w z.2.1
      have hback : other v w.2 = w := by simp [v,other]
      have hyw : y w = move (x w,a) := by
        simp only [y,Function.update_of_ne hv.symm,Function.update_self]
      have hyv : y v = move (x v,c) := Function.update_self _ _ _
      apply Prod.ext
      · apply Subtype.ext
        apply Prod.ext
        · change Function.update (Function.update y v (move (y v,old (x v,c))))
            (other v w.2) (move (y (other v w.2),old (x w,a))) = x
          rw [hback,hyw,hyv,move_back,move_back]
          funext i
          by_cases hi : i = w
          · subst i
            simp only [Function.update_self]
          · by_cases hj : i = v
            · subst i
              simp only [Function.update_of_ne hv,Function.update_self]
            · simp only [y,Function.update_of_ne hi,Function.update_of_ne hj]
        · exact hback
      · change (v.2,old (y (other v w.2),old (x w,a)),old (y v,old (x v,c))) = z.2
        have old_back (p : Pair q b) : old (move p,old p) = p.2 := by simp [old,move_at]
        rw [hback,hyw,hyv,old_back,old_back]
        rfl)

theorem rival_at (z : Input r q b × Draw r q b) :
    (rival r q b z).1.val.1 z.1.val.2 = move (z.1.val.1 z.1.val.2,z.2.2.1) :=
  (Function.update_of_ne (other_ne z.1.val.2 z.2.1).symm _ _).trans
    (Function.update_self _ _ _)

theorem rival_other (z : Input r q b × Draw r q b) :
    (rival r q b z).1.val.1 (other z.1.val.2 z.2.1) =
      move (z.1.val.1 (other z.1.val.2 z.2.1),z.2.2.2) :=
  Function.update_self _ _ _

theorem rival_else (z : Input r q b × Draw r q b) (i : Row r) (h : i ≠ z.1.val.2)
    (h' : i ≠ other z.1.val.2 z.2.1) : (rival r q b z).1.val.1 i = z.1.val.1 i :=
  (Function.update_of_ne h' _ _).trans (Function.update_of_ne h _ _)

end PathPrinting.Hidden.Parity
