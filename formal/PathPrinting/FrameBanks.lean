module

public import PathPrinting.FrameCodec
public import PathPrinting.FramePay

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Spool
open Paid Observer SimpleGraph

variable {V I : Type} {d m : ℕ} {P : Pricing}
  (D : Observer P) (r : Scribe.Timed P V (Option (State V I d)))

/-- Only the encoded banks are passed between ticks. Observed writes,
debits and the two sensor counters accumulate outside the transition. -/
def play (b : Banks V I d m) : Log (Option Bool × List V) :=
  if _h : b.2.1.val = 0 then ret ((some false,[]),0,0)
  else (D.watch (r (restore b.1) b.2.2.val)).bind fun z =>
    match z.1.1 with
    | none => PMF.pure (((none,[]),z.1.2.1,z.1.2.2),b.2.2.val)
    | some (.inl a) => PMF.pure (((some a,[]),z.1.2.1,z.1.2.2),z.2)
    | some (.inr (v,y)) =>
      (play (advance b y z.2)).map (fun w =>
        Observer.add z.1.2 z.2 ((Scribe.keep v w.1.1,w.1.2),w.2))
termination_by b.2.1.val
decreasing_by simp only [advance]; omega

theorem play_eq (b : Banks V I d m) :
    play D r b = D.execute r b.2.1.val (restore b.1) b.2.2.val := by
  generalize he : b.2.1.val = k
  induction k generalizing b with
  | zero => rw [play,dite_eq_left he,Observer.execute]
  | succ k ih =>
    rw [play,dite_eq_right (by omega),Observer.execute]
    congr 1
    funext z
    rcases z with ⟨⟨_|(a|⟨v,y⟩),q⟩,t⟩
    · rfl
    · rfl
    · dsimp only
      rw [ih (advance b y t) (by simp only [advance,he,Nat.add_sub_cancel])]
      simp only [advance,restore_pack]

variable [Fintype V] {R : Rules} {g n : ℕ} {G : SimpleGraph V} {c : V → ℕ}

def history (r : Writer R g n G c I) (K : ℕ) (M : ℝ) :=
  play (Shot.observer G c) r (boot (2*(driver R g n).depth) (timer R g n K M))

theorem history_eq (hn : Fintype.card V = n) (r : Writer R g n G c I) (K : ℕ) (M : ℝ) :
    history r K M = (driver R g n).ledger r n K M := by
  rw [history,play_eq,Scheme.ledger,hn]
  rfl

end PathPrinting.Electrical.Spool
