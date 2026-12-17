module

public import PathPrinting.FlatState

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Dispatch

open Flat
variable {V A S : Type} [Fintype V] [Fintype A] [Nonempty A] {a F B : ℕ}

theorem act_start (f : S → Output V) {d : Bool} (next : Token A d → S) :
    act f (startOp d next) = launch d (fun i => f (next i)) := by
  cases d
  · simp only [act,startOp,launch,Scribe.keep,Option.toList_none,List.nil_append,Nat.zero_add]
    exact PMF.map_id _
  · rfl

omit [Fintype V] in
theorem settle_launch (q : S → ℕ → Output V) (m : ℕ) {d : Bool}
    (f : Token A d → Paid (Option (Tick V S))) :
    settle q m (launch d f) = launch d (fun i => settle q m (f i)) := by
  cases d
  · rfl
  · exact settle_ticket q m (uniformSymbol A) (Nat.zero_le _) f

variable (r : Dispatch V a) (q : ℕ → StreamState V a → ℕ → Output V)

theorem act_commit (k : Fin (F+1)) (m : Fin (B+1))
    (o : Option (Tick V (StreamState V a))) :
    act (r.future q) (commit k m o) = post (q k.val) m.val (o,0) := by
  rcases o with _ | (b | ⟨v,y⟩) <;> rfl

theorem act_enter (x : StreamState V a) (k : Fin (F+1)) (b : Fin (B+1)) :
    act (r.future q) (startOp (streamDraw x) (r.enter x k b)) =
      settle (q k.val) b.val (r.step x b.val) := by
  rw [act_start,step,issue,launch_send,settle_launch]
  rfl

theorem act_inside (x : StreamState V a) (k : Fin (F+1)) (b : Fin (B+1))
    (i : Inside x B) (hi : r.invariant (⟨x,k,b,some i⟩ : Frame V a F B)) :
    r.future q (⟨x,k,b,some i⟩ : Frame V a F B) =
      act (r.future q) (r.code F B ⟨x,k,b,some i⟩) := by
  obtain ⟨z,u,m⟩ := i
  rw [future,code]
  have hv : (r.table x (balance V b.val) z).Viable u m.val := hi.2.2.valid
  cases he : (r.table x (balance V b.val) z).step u with
  | halt o =>
    rw [Plan.suffix_halt _ he,localOp,act_commit]
  | spend w v =>
    rw [localOp,ite_eq_left (hv.spend he).1,act]
    exact hv.suffix_spend _ he
  | ask p w ok next =>
    rw [localOp,ite_eq_left (hv.ask he).1,act]
    exact hv.suffix_ask _ he

/-- Boundary and local values obey the same one-instruction recurrence.
Inside a tick `value` first finishes the current table and only then
uses the residual global budget for later ticks. -/
theorem value_eq (F B : ℕ) :
    Value (r.code F B) r.invariant r.value := by
  unfold value
  rintro ⟨x,k,b,_ | i⟩ hi
  · rw [future,code]
    split
    · rename_i h
      rw [h,Scribe.drive]
      rfl
    · rename_i h
      rw [act_enter,← drive_succ,show (debit k 1).val+1 = k.val by simp only [debit]; omega]
  · exact r.act_inside _ x k b i hi

end PathPrinting.Forest.Dispatch
