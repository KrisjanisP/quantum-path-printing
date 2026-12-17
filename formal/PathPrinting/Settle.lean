module

public import PathPrinting.Flat
public import PathPrinting.LaunchLaw

@[expose] public section
noncomputable section
namespace PathPrinting.Flat

open Scribe
variable {V S A : Type} (q : S → ℕ → Output V) (m : ℕ)

def post (z : Option (Tick V S) × ℕ) : Output V :=
  match z.1 with
  | none => PMF.pure ((none,[]),m)
  | some (.inl b) => PMF.pure ((some b,[]),z.2)
  | some (.inr (v,y)) =>
    (q y (m-z.2)).map (fun u => (keep v u.1,z.2+u.2))

def settle (p : Paid (Option (Tick V S))) : Output V := p.bind (post q m)

theorem post_add {w : ℕ} (hw : w ≤ m) (z : Option (Tick V S) × ℕ) :
    post q m (z.1,w+z.2) = (post q (m-w) z).map (fun y => (y.1,w+y.2)) := by
  rcases z with ⟨_ | (b | ⟨v,x⟩),i⟩
  · simp only [post,PMF.pure_map,Nat.add_sub_of_le hw]
  · simp only [post,PMF.pure_map]
  · simp only [post,PMF.map_comp,Function.comp_def,Nat.sub_add_eq,Nat.add_assoc]

/-- Debiting an affordable operation before resuming the table
preserves the full timed law, including a later abort. -/
theorem settle_ticket (p : PMF A) {w : ℕ} (hw : w ≤ m)
    (f : A → Paid (Option (Tick V S))) :
    settle q m ((ticket p w).seq f) =
      (ticket p w).seq (fun i => settle q (m-w) (f i)) := by
  simp only [settle,ticket,Paid.seq,PMF.bind_map,PMF.bind_bind,PMF.map_bind,
    Function.comp_def,post_add q m hw]

theorem settle_spend {w : ℕ} (hw : w ≤ m) (p : Paid (Option (Tick V S))) :
    settle q m (Paid.seq (PMF.pure ((),w)) (fun _ => p)) =
      (settle q (m-w) p).map (fun y => (keep none y.1,w+y.2)) := by
  have h := settle_ticket q m (PMF.pure ()) hw (fun _ => p)
  rw [ticket,PMF.pure_map] at h
  rw [h,Paid.seq,PMF.pure_bind]
  rfl

theorem drive_succ (r : Clocked V S) (k : ℕ) (x : S) :
    Scribe.drive r (k+1) x m = settle (Scribe.drive r k) m (r x m) := by
  rw [Scribe.drive]
  rfl

end PathPrinting.Flat
