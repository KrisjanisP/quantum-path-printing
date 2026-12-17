module

public import PathPrinting.JointUsage

@[expose] public section
noncomputable section
namespace PathPrinting

namespace Physical

/-- Local prices concern whole script permutations. Additional work
can be charged per power unit or per instruction (including seed draws). -/
structure ScriptWeights where
  query : ℕ
  perm : ℕ
  power : ℕ
  step : ℕ

def ScriptWeights.cost (Q : ScriptWeights) (w : ℕ) (b : Reader.Counts) :=
  Q.query*b.1 + Q.perm*b.2 + Q.power*w + Q.step

def ScriptWeights.rate (Q : ScriptWeights) (l : ℕ) :=
  Q.query*(6*(l+1)) + Q.perm*(12*(l+1)+4) + Q.power

theorem Reader.Inventory.cost {l w : ℕ} {b : Reader.Counts} (h : Inventory l w b)
    (Q : ScriptWeights) : Q.cost w b ≤ Q.rate l*w+Q.step := by
  unfold ScriptWeights.cost ScriptWeights.rate
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc Q.query,Nat.mul_assoc Q.perm]
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add
    (Nat.mul_le_mul_left _ h.bound.1) (Nat.mul_le_mul_left _ h.bound.2)) _) _

end Physical

namespace Forest
open Physical
variable {V A : Type} [Fintype V] {G : SimpleGraph V} {s t : V} {a D r l : ℕ}
  {hr : G.Reachable s t} {price : ℕ → ℝ}
  {P : ClockProgram (Classical.choice hr) a (fun _ => slotCapacity D)}
  {U : P.Engines} {E : P.Devices (Nat.clog 2 D)} {S : Ports G (Nat.clog 2 D)}
  {label : V ↪ Word (Nat.clog 2 (Fintype.card V))}
  {B : Adapter V A (Nat.clog 2 D) r l} {O : A → Word r}
  {h : P.Fitted S label E} {hd : P.Priced U} {hb : B.Supplies O S}

/-- A compiler need only bound its additional instruction cost on
individual source registers. The adaptive error analysis is unchanged. -/
theorem TracedQueries.weighted (ht : TracedQueries price h hd hb)
    (Q : ScriptWeights) (f : Work V a → ℕ)
    (hf : ∀ x, f x ≤ Q.cost (Flat.debit (h.oracle hd hb x)) (h.counts hd hb x))
    (m : Scratch (Nat.clog 2 (Fintype.card V))) {K : ℕ} (hk : K ≤ Fintype.card V) :
    let n := Fintype.card V
    let M := 2*D*n
    let z := Flat.reprice (h.oracle hd hb) f (limit n a K M) (scaleLoad P.machine K M,m)
    let t₀ := price (G.dist s t)
    z.map Prod.fst = (scaleRun P.machine K M).map Prod.fst ∧
      z.Bound ((Q.rate l+5*Q.step)*powerCutoff n K M + Q.step*startup n a) ∧
      (G.dist s t ≤ K → z.Meets (Flat.OnTime (Printed G s t) t₀ (startup n a))
        (((Q.rate l:ℝ)+5*Q.step)*t₀+Q.step*startup n a) (1/(n:ℝ)^a)) :=
  ht.reprice f (fun x => (hf x).trans ((h.inventory hd hb x).cost Q)) m hk

end Forest
end PathPrinting
