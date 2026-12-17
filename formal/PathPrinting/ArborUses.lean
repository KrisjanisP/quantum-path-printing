module

public import PathPrinting.ArborBound

@[expose] public section
noncomputable section
namespace PathPrinting.Dialogue

theorem Uses.weaken {Ω A : Type} {q : Menu Ω} {P Q : q.Index → Prop}
    {t : Dialogue q A} (h : t.Uses P) (hPQ : ∀ i, P i → Q i) : t.Uses Q := by
  induction t with
  | stop => trivial
  | ask i k ih => exact ⟨hPQ i h.1,fun x => ih x (h.2 x)⟩

end PathPrinting.Dialogue

namespace PathPrinting.Forest.Arbor
open CutPlan Scribe

section Scan

variable {Ω : Type} {q : Menu Ω} {P : q.Index → Prop}

private theorem count_uses {V : Type}
    (read : V → V → Dialogue q (Option (V × V)))
    (hread : ∀ x y, (read x y).Uses P) (y : V) (n : ℕ) (x : V) :
    (count read y n x).Uses P := by
  induction n generalizing x with
  | zero => trivial
  | succ n ih =>
    rw [count]
    apply (hread x y).bind
    rintro (_ | ⟨_,v⟩)
    · trivial
    · exact (ih v).post _

private theorem overloaded_uses {I : Type} [DecidableEq I]
    (read : I → Dialogue q (ℕ × ℕ)) (hread : ∀ i, (read i).Uses P)
    (b : ℕ) (l : List I) : (overloaded read b l).Uses P := by
  induction l with
  | nil => trivial
  | cons j l ih =>
    rw [overloaded]
    exact (hread j).bind fun _ => ih.post _

private theorem prepare_uses {V : Type} {G : SimpleGraph V} (Q : CutPlan G)
    (x y : V) (i : ℕ) (A : Q.Stamps)
    (single : Fin Q.L → V → V → Dialogue q (Option (V × V)))
    (joint : Finset (Fin Q.L) → V → V → Dialogue q (Option (V × V)))
    (hs : ∀ j v w, (single j v w).Uses P) (hj : ∀ m v w, (joint m v w).Uses P) :
    (prepare Q x y i A single joint).Uses P := by
  unfold prepare
  exact (overloaded_uses _ (fun j => count_uses _ (hs j) y _ x) _ _).bind
    fun r => (count_uses _ (hj (Q.marked A i ∪ r.1)) y _ x).post _

end Scan

variable {V : Type} [Fintype V] {a T : ℕ}

def cold {V : Type} [Fintype V] {a : ℕ} (i : Call V a) : Prop := callOK i ∧ i ≠ .draw

private theorem ask_ok (i : Call V a) (h : callOK i) : (ask i).Uses callOK :=
  Dialogue.Uses.request (q := alphabet V a) h

private theorem ask_cold (i : Call V a) (h : callOK i) (hd : i ≠ .draw) :
    (ask i).Uses cold :=
  Dialogue.Uses.request (q := alphabet V a) ⟨h,hd⟩

variable (b : Setup V) (z : Symbol V a) (hT : SizeOK V T)

include hT

private theorem exit_ok (s : Frames V a) (A : Dates V a) (x : V) :
    (exit b T z s A x).Uses cold := by
  unfold exit
  split
  · trivial
  · rcases saved s with _ | ⟨j,k⟩
    · exact ask_cold (.edge ⟨T,z,A,0,x⟩ (.escape s.length) x b.t) hT (fun h => nomatch h)
    · refine (ask_cold (.read ⟨T,z,A,j,x⟩ k) hT (fun h => nomatch h)).bind fun r => ?_
      cases b.decode r with
      | none => trivial
      | some v =>
        exact ask_cold (.edge ⟨T,z,A,j,x⟩ (.escape s.length) x v) hT (fun h => nomatch h)

private theorem tally_ok (s : Frames V a) (A : Dates V a) (x y : V) :
    (tally b T z s A x y).Uses cold := by
  unfold tally
  exact prepare_uses _ _ _ _ _ _ _
    (fun _ _ _ => ask_cold _ hT (fun h => nomatch h))
    (fun _ _ _ => ask_cold _ hT (fun h => nomatch h))

private theorem cross_ok (s : Frames V a) (A : Dates V a) (x y : V) :
    (cross b T z s A x y).Uses cold := by
  unfold cross
  exact ask_cold _ hT (fun h => nomatch h)

private theorem save_ok (s : Frames V a) (A : Dates V a) (x : V) (e : Option (V × V)) :
    (save b T z s A x e).Uses cold := by
  rcases e with _ | ⟨u,v⟩
  · trivial
  · rw [save]
    split
    · trivial
    · exact (ask_cold (.estimate ⟨T,z,A,latest s,x⟩) hT (fun h => nomatch h)).bind fun U =>
        (ask_cold (.estimate ⟨T,z,A,s.length,x⟩) hT (fun h => nomatch h)).bind fun B =>
          ask_cold (.tag ⟨T,z,A,latest s,x⟩ u v U B) hT (fun h => nomatch h)

private theorem down_ok (s : Frames V a) (A : Dates V a) (x : V) :
    (down b T z s A x).Uses cold := by
  unfold down
  exact (exit_ok b z hT s A x).bind fun e =>
    (tally_ok b z hT s A x _).bind fun _ => (save_ok b z hT s A x e).post _

private theorem across_ok (n : ℕ) (k : Option (Label V a))
    (s : Frames V a) (A : Dates V a) (x : V) :
    (across b T z n k s A x).Uses cold := by
  unfold across
  exact (exit_ok b z hT s A x).bind fun e => (cross_ok b z hT s A x _).post _

private theorem move_ok (u : Raw b.s T a) : (move b T z u).Uses cold := by
  rcases u with ⟨phase,s,A,x⟩
  cases phase with
  | enter =>
    rw [move]
    split
    · trivial
    · split
      · exact down_ok b z hT s A x
      · trivial
  | back =>
    rcases s with _ | ⟨⟨_ | _ | n,k⟩,s⟩
    · trivial
    · trivial
    · trivial
    · exact across_ok b z hT n k s A x

theorem tick_ok (lim : Limits) (B : ℕ) (write : Bool) (r : Store V lim B) :
    (tick b T z lim B write r).Uses cold := by
  unfold tick
  rcases unpack (shape b.s T a) (names V) (tags V a) r with _ | ⟨u,n⟩
  · trivial
  · dsimp only
    split
    · exact (move_ok b z hT u).post _
    · trivial

private theorem relay_ok (x : Desk V T a) : ((relay b T a).step x).Uses callOK := by
  rcases x with ⟨i,_ | ⟨z,w,j,s⟩⟩
  · cases hi : i.val with
    | zero => simp only [Relay.step,hi,Dialogue.Uses]
    | succ n =>
      simp only [Relay.step,hi]
      exact (ask_ok (.draw : Call V a) trivial).bind fun z =>
        (ask_ok (.root T z) hT).post _
  · cases hj : j.val with
    | zero => simp only [Relay.step,hj,Dialogue.Uses]
    | succ n =>
      simp only [Relay.step,hj]
      exact ((tick_ok b z hT _ _ w s).weaken (fun _ h => h.1)).post _

omit hT

theorem program_ok {V : Type} [Fintype V] (b : Setup V) (a : ℕ) (x : StreamState V a) :
    (program b a x).Uses callOK := by
  rcases x with _ | ⟨i,x⟩
  · exact (ask_ok (.scale : Call V (a+2)) trivial).post _
  · have hT : SizeOK V i.val := ⟨Nat.le_of_lt_succ i.isLt,i.dyadic⟩
    exact (relay_ok b hT x).post _

end PathPrinting.Forest.Arbor
