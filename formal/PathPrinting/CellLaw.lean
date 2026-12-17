module

public import PathPrinting.OneWrite
public import PathPrinting.ControllerCell
public import PathPrinting.WriteSlot
public import PathPrinting.PassEngine

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.CutPlan.Meter

open SimpleGraph
variable {V : Type} [Fintype V] {G : SimpleGraph V} {Q : CutPlan G} {r L : ℕ}
  (D : Meter Q r L)

/-- A guard is an atomic paid call at this interface. The next guard
receives only a cell decoded from the bounded store. -/
def tick (lim : Limits) (B : ℕ) (write : Bool) : Scribe V (Option (Cell V lim B)) :=
  fun z => match unpack Q r L z with
  | none => Paid.ret (.inl false)
  | some (x,n) => (D.guard B write x n).send fun a =>
      match a with
      | none => .inl (stopped B x n).1
      | some (y,m,out) => .inr (out.head?,y.store lim B m)

theorem tick_play (lim : Limits) (B : ℕ) (write : Bool) (k : ℕ) (x : Q.Control r L)
    {n : ℕ} (hn : n ≤ B) :
    Scribe.run (D.tick lim B write) k (x.store lim B n) = D.play lim B write k x n := by
  induction k generalizing x n with
  | zero => rfl
  | succ k ih =>
    rw [Scribe.run,play]
    conv_lhs => arg 1; rw [tick,x.unpack_store lim B n hn]
    by_cases hx : x.Fits lim
    · simp only [hx,↓reduceIte]
      rw [Paid.seq_send]
      apply Paid.seq_congr
      rintro (_|⟨y,m,out⟩) i hi
      · rfl
      · obtain ⟨hm,hlen,_⟩ := D.guard_slot B write x n y m out i hi
        have he : out.head?.toList = out := by
          rcases out with _|⟨v,_|⟨w,l⟩⟩
          · rfl
          · rfl
          · simp at hlen
        dsimp only
        rw [ih y hm]
        congr 1
        funext w
        simp only [Scribe.append,attach,he]
    · simp only [hx,↓reduceIte,Paid.ret_seq]

theorem tick_run (T a : ℕ) (write : Bool) :
    let lim := memory (Fintype.card V) a
    let B := Q.N^12*T
    Scribe.run (D.tick lim B write) (2*B+1) ((Q.start r L).store lim B 0) = D.run T a write :=
  D.tick_play _ _ _ _ _ (Nat.zero_le _)

end PathPrinting.Forest.CutPlan.Meter
