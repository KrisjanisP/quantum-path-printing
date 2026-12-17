module

public import PathPrinting.ArborRack

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor
open Dialogue CutPlan Scribe

variable {V : Type} [Fintype V] {T a d : ℕ} (b : Setup V) (z : Symbol V a)
    {F : ∀ i, Finset ((alphabet V a).Answer i)}
    (ha : a+20 ≤ Nat.clog 2 (Fintype.card V)) (hT : SizeOK V T)
    (hf : ∀ i, (F i).card ≤ 2^(d*Nat.clog 2 (Fintype.card V)))

def officeWidth (a d : ℕ) := a + 210 + 7*(d+1)

private theorem ask_depth (i : Call V a) : Depth (ask i) 1 :=
  ⟨by decide,fun _ => trivial⟩

private theorem exit_depth (s : Frames V a) (A : Dates V a) (x : V) :
    Depth (exit b T z s A x) 2 := by
  unfold exit
  split
  · trivial
  · rcases saved s with _ | ⟨j,k⟩
    · exact (ask_depth _).mono (by decide)
    · refine (ask_depth _).bind (e := 1) fun r => ?_
      cases b.decode r with
      | none => trivial
      | some v => exact ask_depth _

private theorem save_depth (s : Frames V a) (A : Dates V a) (x : V) (e : Option (V × V)) :
    Depth (save b T z s A x e) 3 := by
  rcases e with _ | ⟨u,v⟩
  · trivial
  · rw [save]
    split
    · trivial
    · exact (ask_depth _).bind (e := 2) fun U =>
        (ask_depth _).bind (e := 1) fun B => ask_depth _

include ha hT hf

theorem tally_packed (s : Frames V a) (A : Dates V a) (x y : V) :
    Packed F (tally b T z s A x y) (Nat.clog 2 (Fintype.card V)) (a+200+2*(d+1)) := by
  have hr : (shape b.s T a).ScanRoom (Nat.clog 2 (Fintype.card V)) a :=
    scheme_room (.nil : (⊥ : SimpleGraph V).Walk b.s b.s) T a hT.1 ha
  unfold tally
  apply prepare_packed _ hr
  all_goals
    intro j v w
    exact (Packed.depth (ask_depth _) (by omega) hf).mono (by omega)

theorem down_packed (s : Frames V a) (A : Dates V a) (x : V) :
    Packed F (down b T z s A x) (Nat.clog 2 (Fintype.card V)) (officeWidth a d) := by
  have hl : 1 ≤ Nat.clog 2 (Fintype.card V) := by omega
  unfold down
  refine Packed.mono (Packed.bind (Packed.depth (exit_depth b (T := T) z s A x) hl hf) hl
    (e := a+200+2*(d+1)+((d+1)*3+1)) ?_) (by unfold officeWidth; omega)
  intro e
  exact (tally_packed b z ha hT hf s A x _).bind hl (fun _ =>
    (Packed.depth (save_depth b z s A x e) hl hf).post _)

theorem move_packed (u : Raw b.s T a) :
    Packed F (move b T z u) (Nat.clog 2 (Fintype.card V)) (officeWidth a d) := by
  rcases u with ⟨phase,s,A,x⟩
  cases phase with
  | enter =>
    rw [move]
    split
    · exact .stop _
    · split
      · exact down_packed b z ha hT hf s A x
      · exact .stop _
  | back =>
    rcases s with _ | ⟨⟨_ | _ | n,k⟩,s⟩
    · exact .stop _
    · exact .stop _
    · exact .stop _
    · have h : Depth (across b T z n k s A x) 3 := by
        unfold across
        exact (exit_depth b z s A x).bind (e := 1) fun _ =>
          (ask_depth _).bind (e := 0) fun _ => trivial
      exact (Packed.depth h (by omega) hf).mono (by unfold officeWidth; omega)

theorem tick_packed (lim : Limits) (B : ℕ) (write : Bool) (r : Store V lim B) :
    Packed F (tick b T z lim B write r) (Nat.clog 2 (Fintype.card V)) (officeWidth a d) := by
  unfold tick
  rcases unpack (shape b.s T a) (names V) (tags V a) r with _ | ⟨u,n⟩
  · exact .stop _
  · dsimp only
    split
    · exact (move_packed b z ha hT hf u).post _
    · exact .stop _

theorem relay_packed (x : Desk V T a) :
    Packed F ((relay b T a).step x) (Nat.clog 2 (Fintype.card V)) (officeWidth a d) := by
  rcases x with ⟨i,_ | ⟨z,w,j,s⟩⟩
  · cases hi : i.val with
    | zero => simp only [Relay.step,hi]; exact .stop _
    | succ n =>
      simp only [Relay.step,hi]
      refine (Packed.depth (k := 2) ?_ (by omega) hf).mono (by unfold officeWidth; omega)
      exact (ask_depth _).bind (e := 1) fun _ => (ask_depth _).bind (e := 0) fun _ => trivial
  · cases hj : j.val with
    | zero => simp only [Relay.step,hj]; exact .stop _
    | succ n =>
      simp only [Relay.step,hj]
      exact (tick_packed b z ha hT hf _ _ w s).post _

omit ha hT hf

theorem program_packed {F : ∀ i, Finset ((alphabet V (a+2)).Answer i)}
    (ha : a+22 ≤ Nat.clog 2 (Fintype.card V))
    (hf : ∀ i, (F i).card ≤ 2^(d*Nat.clog 2 (Fintype.card V))) (x : StreamState V a) :
    Packed F (program b a x) (Nat.clog 2 (Fintype.card V)) (officeWidth (a+2) d) := by
  rcases x with _ | ⟨i,x⟩
  · exact ((Packed.depth (ask_depth (.scale : Call V (a+2))) (by omega) hf).post _).mono
      (by unfold officeWidth; omega)
  · have h : SizeOK V i.val := ⟨Nat.le_of_lt_succ i.isLt,i.dyadic⟩
    exact (relay_packed b (by omega) h hf x).post _

end PathPrinting.Forest.Arbor
