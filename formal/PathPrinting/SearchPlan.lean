module

public import PathPrinting.AttemptCost
public import PathPrinting.ClockCost
public import PathPrinting.DriveCost
public import PathPrinting.LadderCost

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Search

open Schedule
open scoped PathPrinting.GraphFlow
variable {V : Type} [Fintype V] {G : SimpleGraph V} (Q : Search G)

lemma check_cost (n k : ℕ) (i : Q.Clock) (l : Fin (rounds V)) (j : Q.Scale)
    (x y : V) (t : ℕ) (ht : t < k) :
    Q.Within n k (Q.rate i + 5*(n*Q.rate i))
      (fun e ω => Q.checkDraw e i l j x y (t,ω (l,i,j,x,y) t)) := by
  have hd : Q.Within n k (steps (longClock i) 17)
      (fun _ ω => ω (l,i,j,x,y) t) := Strategy.draw _ _ ht
  exact (hd.mono (show steps (longClock i) 17 ≤ Q.rate i from le_max_right _ _)).bind
    (fun z e _ => Q.checkDraw e i l j x y (t,z))
    (fun z => Q.attempt_cost n k (if h : t < k then some (l,.inr ⟨t,h⟩) else none) i j x y z)

lemma retry_cost (n k : ℕ) (i : Q.Clock) (l : Fin (rounds V)) (j : Q.Scale)
    (x y : V) (t r : ℕ) (h : t+r ≤ k) :
    Q.Within n k (r*(Q.rate i + 5*(n*Q.rate i))) (fun e ω =>
      retry (Q.checkDraw e i l j x y) r
        (fun a => (t+a,ω (l,i,j,x,y) (t+a)))) := by
  induction r generalizing t with
  | zero => exact Within.const none
  | succ r ih =>
    rw [Nat.succ_mul,add_comm]
    have hc := (Q.check_cost n k i l j x y t (by omega)).bind
      (l := r*(Q.rate i + 5*(n*Q.rate i)))
      (fun z e ω => match z with
        | none => retry (Q.checkDraw e i l j x y) r
            (fun a => (t+1+a,ω (l,i,j,x,y) (t+1+a)))
        | some uv => some uv)
      (by
        rintro (_|uv)
        · exact ih (t+1) (by omega)
        · exact Within.const _)
    convert hc using 1
    funext e ω
    rw [retry]
    simp only [Nat.add_zero, Nat.add_assoc, Nat.add_comm 1]
    cases Q.checkDraw e i l j x y (t,ω (l,i,j,x,y) t) <;> rfl

def splitCost (n k : ℕ) (i : Q.Clock) :=
  (Q.b+2)*(n*Q.rate i) + k*(Q.rate i + 5*(n*Q.rate i))

lemma split_cost (n k : ℕ) (i : Q.Clock) (f : ℕ) (x y : V) :
    Q.Within n k (Q.splitCost n k i) (fun e ω => Q.trySplit e ω i f x y) := by
  by_cases hf : f < rounds V
  · let l : Fin (rounds V) := ⟨f,hf⟩
    have h := (Q.ladder_cost n k i l x y).bind
      (l := k*(Q.rate i + 5*(n*Q.rate i)))
      (fun j e ω => retry (Q.checkDraw e i l j x y) k (fun t => (t,ω (l,i,j,x,y) t)))
      (fun j => by simpa only [Nat.zero_add] using Q.retry_cost n k i l j x y 0 k (by omega))
    simpa only [trySplit,dite_eq_left hf,splitCost,l] using h
  · simp only [trySplit,dite_eq_right hf]
    exact Within.const _

def followCost (n k : ℕ) (i : Q.Clock) :=
  (n*Q.followTests k + rounds V*k)*Q.rate i

theorem follow_strategy (n k : ℕ) (i : Q.Clock) (x y : V) :
    Q.Within n k (Q.followCost n k i)
      (fun e ω => drive Q.P (Q.ask e i) (Q.trySplit e ω i) (rounds V) x y) := by
  rw [show Q.followCost n k i = rounds V*(2*(n*Q.rate i)+Q.splitCost n k i) by
    unfold followCost followTests splitCost; ring]
  exact Q.drive_cost n k (fun e => Q.ask e i) (fun e ω => Q.trySplit e ω i)
    _ _ (Q.ask_cost n k i) (Q.split_cost n k i) (rounds V) x y

/-- A missed deadline pays just the full calibration prefix. -/
def charge (n k : ℕ) (e : Q.Observations k) :=
  match Q.stop (Q.slice e none) with
  | none => prefixCost n (Q.K+1)
  | some i => Q.powers n k i

/-- One adaptive strategy, with a bound depending on the clock it
actually selects. No knowledge of the component volume is supplied. -/
theorem run_strategy (n k : ℕ) (x y : V) :
    Q.Strategy n k (fun e ω => Q.run e ω x y) (fun e _ => Q.charge n k e) := by
  have h := Strategy.bind
    (fun o e ω => o.map fun i =>
      (i,drive Q.P (Q.ask e i) (Q.trySplit e ω i) (rounds V) x y))
    (fun o _ _ => o.elim 0 (Q.followCost n k))
    (Q.stop_strategy n k)
    (by
      rintro (_|i)
      · exact Strategy.pure none
      · exact (Q.follow_strategy n k i x y).map (fun z => some (i,z)))
  apply Strategy.weaken h
  intro e _
  unfold charge
  cases Q.stop (Q.slice e none) <;> exact le_rfl

end PathPrinting.Forest.Search
