module

public import PathPrinting.SharedMachine
public import PathPrinting.FrameBanks

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Spool
open Paid

variable {V I : Type} {P : Pricing} {d m : ℕ}
  (D : Observer P) (r : Option (State V I d) → Timetable P d (Tick V (Option (State V I d))))

def reset (d m : ℕ) : Banks V I d m :=
  (none, ⟨Script.fuel d+1, by omega⟩, ⟨0, by omega⟩)

def record (b : Banks V I d m) (y : Option (State V I d)) (u : ℕ) : Banks V I d m :=
  (pack y, ⟨b.2.1.val-1, lt_of_le_of_lt (Nat.sub_le ..) b.2.1.isLt⟩,
    ⟨min u m, by omega⟩)

def replay (b : Banks V I d m) : Paid ((Option Bool × List V) × ℕ × ℕ × ℕ) :=
  if _h : b.2.1.val = 0 then ret ((some false,[]),0,0,0)
  else (D.watch ((r (restore b.1)).bounded b.2.2)).bind fun z =>
    let a := z.1.1.2.2
    let c := z.1.2
    match z.1.1.1 with
    | none => PMF.pure (((none,[]),a,c),z.2)
    | some (.inl q) => PMF.pure (((some q,[]),a,c),z.2)
    | some (.inr (v,y)) =>
      (replay (record b y z.1.1.2.1)).map fun w =>
        ((Scribe.keep v w.1.1,a+w.1.2.1,c.1+w.1.2.2.1,c.2+w.1.2.2.2),z.2+w.2)
termination_by b.2.1.val
decreasing_by simp only [record]; omega

theorem replay_eq (b : Banks V I d m) :
    replay D r b = Scribe.absolute D r m b.2.1.val (restore b.1) b.2.2.val := by
  generalize he : b.2.1.val = k
  induction k generalizing b with
  | zero => rw [replay,dite_eq_left he,Scribe.absolute]
  | succ k ih =>
    rw [replay,dite_eq_right (by omega),Timetable.bounded_eq,Scribe.absolute]
    apply Paid.bind_support
    rintro ⟨⟨⟨q,u,a⟩,c⟩,w⟩ hz
    have hr : ((q,u,a),w) ∈ ((r (restore b.1)).logged b.2.2.val m).law.support := by
      rw [← D.watch_law]
      exact (PMF.mem_support_map_iff _ _ _).mpr ⟨_,hz,rfl⟩
    have ht : b.2.2.val ≤ m := by omega
    obtain ⟨hu,hu_bound,_⟩ := (r (restore b.1)).logged_bound b.2.2.val m ht _ hr
    dsimp only at hu hu_bound
    subst u
    rcases q with _ | (q|⟨v,y⟩)
    · rfl
    · rfl
    · dsimp only
      rw [ih (record b y (b.2.2.val+w)) (by simp only [record,he,Nat.add_sub_cancel])]
      simp only [record,restore_pack,Nat.min_eq_left hu_bound]

end PathPrinting.Electrical.Spool
